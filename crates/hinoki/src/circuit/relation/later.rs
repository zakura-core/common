//! The terms of the gates of compiled shapes, written after the gates.
//!
//! The gates are written on one thread, in order: reading a gate's cells
//! gives each its slot, and the slots are in the order of the reads. That
//! thread is what the rest of a key waits for. What a gate of a compiled
//! shape then writes to the table of terms depends on nothing after it:
//! how many terms is the shape's, and each term is the slot of one of the
//! gate's cells with a coefficient of the shape. So such a gate only takes
//! its place in the table, and the terms of all of them are written
//! afterwards on all workers, each worker into its own part of the table,
//! which no thread has touched before it. A gate leaves the slots of its
//! cells with its place, so the table is written from what was left alone,
//! while the thread that wrote the gates goes on.

use alloc::{boxed::Box, sync::Arc, vec::Vec};
use core::mem::MaybeUninit;

use super::{Coefficient, CompiledShape, Var};

type Term = (Var, Coefficient);

/// A part of the table of terms.
enum Part {
    /// Terms written in their turn, which are these of the terms written
    /// so far.
    Written(core::ops::Range<usize>),
    /// The terms of a gate of a shape, whose cells have these slots.
    Gate(Arc<CompiledShape>, Box<[Var]>),
}

/// The parts of the table of terms, in the order of the table.
#[derive(Default)]
pub(super) struct Later {
    parts: Vec<(Part, usize)>,
    /// How many of the terms written in their turn are in a part.
    written: usize,
    /// How many terms the gates have left for later.
    pub(super) terms: usize,
}

impl Later {
    /// Whether a gate has left its terms for later.
    pub(super) fn is_empty(&self) -> bool {
        self.terms == 0
    }

    fn close(&mut self, written: usize) {
        if written != self.written {
            let part = Part::Written(self.written..written);
            self.parts.push((part, written - self.written));
            self.written = written;
        }
    }

    /// Leave the terms of a gate of `shape` for later, with the slots of
    /// its cells as [`CompiledShape::write`] takes them. They come after
    /// the `written` terms written in their turn so far.
    pub(super) fn leave(&mut self, written: usize, shape: Arc<CompiledShape>, slots: Box<[Var]>) {
        self.close(written);
        let terms = shape.terms();
        self.parts.push((Part::Gate(shape, slots), terms));
        self.terms += terms;
    }

    /// The whole table: `written`, the terms written in their turn, with
    /// the terms of each gate that left them where the gate took its
    /// place. It reads nothing else, so it can be made beside whatever
    /// comes after the gates.
    ///
    /// The table has room for `room` terms, or for itself if that is more.
    /// It is written by all workers, or by this thread if not
    /// `on_all_workers`.
    pub(super) fn write(
        mut self,
        written: &[Term],
        room: usize,
        on_all_workers: bool,
    ) -> Vec<Term> {
        self.close(written.len());
        let len = written.len() + self.terms;
        let mut table: Vec<Term> = Vec::with_capacity(room.max(len));
        // A worker takes a run of parts of about this many terms.
        let run = (len / (8 * crate::multicore::current_num_threads())).max(1 << 10);
        let mut runs = Vec::new();
        let mut rest = &mut table.spare_capacity_mut()[..len];
        let mut parts = self.parts.into_iter().peekable();
        while parts.peek().is_some() {
            let mut terms = 0;
            let mut taken = Vec::new();
            while terms < run
                && let Some(part) = parts.next()
            {
                terms += part.1;
                taken.push(part);
            }
            let (room, left) = rest.split_at_mut(terms);
            runs.push((taken, room));
            rest = left;
        }
        assert!(rest.is_empty(), "the parts are the table");
        // A worker frees the parts that it has written: the cells of a
        // gate are an allocation each.
        let write = |(parts, mut room): (Vec<(Part, usize)>, &mut [MaybeUninit<Term>])| {
            let mut ordered: Vec<Term> = Vec::new();
            for (part, terms) in parts {
                let (here, after) = room.split_at_mut(terms);
                room = after;
                match part {
                    Part::Written(range) => {
                        assert_eq!(here.len(), range.len());
                        for (to, &term) in here.iter_mut().zip(&written[range]) {
                            to.write(term);
                        }
                    }
                    Part::Gate(shape, slots) => shape.write(&slots, here, &mut ordered),
                }
            }
        };
        #[cfg(feature = "multicore")]
        if on_all_workers {
            use crate::multicore::prelude::*;
            runs.into_par_iter().for_each(write);
        } else {
            runs.into_iter().for_each(write);
        }
        #[cfg(not(feature = "multicore"))]
        {
            let _ = on_all_workers;
            runs.into_iter().for_each(write);
        }
        // SAFETY: the runs are the first `len` entries of the table, since
        // nothing was left of them, and the parts of a run are the run:
        // `split_at_mut` gives each part its terms, and panics for a part
        // past the run. A part writes every term of its own: a written
        // part has as many terms as its range, as `close` made it, and
        // `CompiledShape::write` checks that it was given as many terms
        // as it wrote.
        #[allow(unsafe_code)]
        unsafe {
            table.set_len(len);
        }
        table
    }
}
