//! Tables with an entry for every cell of a circuit.
//!
//! A circuit reads a small part of its cells: the rows of a column that
//! nothing is assigned to are cells too. So a table here keeps its entries
//! in pages and has a page only where an entry was written. A cell that
//! nothing has said anything about is the zero of its table, and reading it
//! takes no memory.
//!
//! One vector with an entry for each cell would be written for every cell,
//! or would count on the allocator handing out memory that nothing has
//! written, which it does for some sizes and at some times only.

use alloc::{boxed::Box, vec, vec::Vec};
use core::ops::Range;

use ff::PrimeField;
use pasta_curves::pallas::Base as Fp;

/// An entry for each of `len` things, zero until it is written, in pages of
/// `N` entries. The last page has the entries that are left.
#[derive(Clone)]
struct Sparse<T, const N: usize> {
    pages: Vec<Option<Box<[T]>>>,
    len: usize,
}

impl<T: Copy + Default, const N: usize> Sparse<T, N> {
    fn new(len: usize) -> Self {
        Self {
            pages: (0..len.div_ceil(N)).map(|_| None).collect(),
            len,
        }
    }

    /// The entry, which is one of the `len`.
    #[inline]
    fn get(&self, index: usize) -> T {
        match &self.pages[index / N] {
            Some(page) => page[index % N],
            None => {
                assert!(index < self.len);
                T::default()
            }
        }
    }

    #[inline]
    fn entry(&mut self, index: usize) -> &mut T {
        &mut self.page(index / N)[index % N]
    }

    fn page(&mut self, page: usize) -> &mut [T] {
        let len = self.len;
        self.pages[page].get_or_insert_with(|| {
            // A page that the table has holds at least one of its entries.
            vec![T::default(); N.min(len - page * N)].into_boxed_slice()
        })
    }

    /// The entries of `range`, a page of them at a time, in order.
    fn each_piece(&mut self, range: Range<usize>, mut each: impl FnMut(&mut [T])) {
        assert!(range.start <= range.end && range.end <= self.len);
        let mut at = range.start;
        while at < range.end {
            let end = range.end.min((at / N + 1) * N);
            each(&mut self.page(at / N)[at % N..][..end - at]);
            at = end;
        }
    }
}

/// How many bits each cell is known to fit in. At first a cell is as wide
/// as a field element.
///
/// An entry is how many bits narrower than that the cell is, so that a cell
/// that nothing has narrowed is zero.
pub struct Widths(Sparse<u8, 4096>);

impl Widths {
    /// The width of a cell that nothing has narrowed.
    pub const FULL: u8 = Fp::NUM_BITS as u8;

    pub(crate) fn new(cells: usize) -> Self {
        Self(Sparse::new(cells))
    }

    pub(crate) fn len(&self) -> usize {
        self.0.len
    }

    #[inline]
    pub(crate) fn get(&self, cell: usize) -> u8 {
        Self::FULL - self.0.get(cell)
    }

    /// Give `cell` a width, which is at most [`Self::FULL`].
    #[inline]
    pub(crate) fn set(&mut self, cell: usize, width: u8) {
        // A cell that stays as wide as it is needs no page.
        if width != self.get(cell) {
            *self.0.entry(cell) = Self::FULL - width;
        }
    }

    /// Make `cell` no wider than `width`.
    #[inline]
    pub(crate) fn narrow(&mut self, cell: usize, width: u8) {
        if width < self.get(cell) {
            *self.0.entry(cell) = Self::FULL - width;
        }
    }

    /// Make each of `cells` no wider than `width`, but for the ones at
    /// `kept` from the first of them, which stay as wide as they are.
    pub(crate) fn narrow_but(&mut self, cells: Range<usize>, kept: &[u32], width: u8) {
        let start = cells.start;
        let before: Vec<u8> = (kept.iter())
            .map(|&at| self.0.get(start + at as usize))
            .collect();
        let narrower = Self::FULL.saturating_sub(width);
        self.0.each_piece(cells, |piece| {
            for entry in piece {
                *entry = (*entry).max(narrower);
            }
        });
        for (&at, before) in kept.iter().zip(before) {
            *self.0.entry(start + at as usize) = before;
        }
    }
}

#[cfg(test)]
impl From<Vec<u8>> for Widths {
    fn from(given: Vec<u8>) -> Self {
        let mut widths = Self::new(given.len());
        for (cell, width) in given.into_iter().enumerate() {
            widths.set(cell, width);
        }
        widths
    }
}

/// A number for each cell that has been given one, and none at first.
///
/// An entry is one more than the number, so that a cell without one is
/// zero.
pub(crate) struct Numbered(Sparse<u32, 1024>);

impl Numbered {
    pub(crate) fn new(cells: usize) -> Self {
        Self(Sparse::new(cells))
    }

    #[inline]
    pub(crate) fn get(&self, cell: usize) -> Option<u32> {
        self.0.get(cell).checked_sub(1)
    }

    /// Give `cell` a number. The largest number has no entry.
    #[inline]
    pub(crate) fn set(&mut self, cell: usize, number: u32) -> Result<(), &'static str> {
        *self.0.entry(cell) = number.checked_add(1).ok_or("too many numbered cells")?;
        Ok(())
    }

    /// The cells that have a number, in order, each with its number.
    #[cfg(any(test, debug_assertions))]
    pub(crate) fn numbered(&self) -> impl Iterator<Item = (usize, u32)> + '_ {
        let pages = self.0.pages.iter().enumerate();
        pages.flat_map(|(page, entries)| {
            let entries = entries
                .iter()
                .flat_map(|entries| entries.iter().enumerate());
            entries.filter_map(move |(at, entry)| Some((page * 1024 + at, entry.checked_sub(1)?)))
        })
    }
}

/// How many times each cell was counted, none at first.
pub(crate) struct Counts(Sparse<u64, 512>);

impl Counts {
    pub(crate) fn new(cells: usize) -> Self {
        Self(Sparse::new(cells))
    }

    #[inline]
    pub(crate) fn get(&self, cell: usize) -> u64 {
        self.0.get(cell)
    }

    /// Count `cell` another `times`.
    #[inline]
    pub(crate) fn add(&mut self, cell: usize, times: u64) {
        *self.0.entry(cell) += times;
    }
}

/// A flag for each of a number of things, a bit each, all clear at first.
#[derive(Clone)]
pub(crate) struct Flags(Sparse<u64, 512>);

impl Flags {
    pub(crate) fn new(len: usize) -> Self {
        Self(Sparse::new(len.div_ceil(64)))
    }

    /// Whether the flag is set. A flag past the last is clear.
    #[inline]
    pub(crate) fn get(&self, index: usize) -> bool {
        index / 64 < self.0.len && self.0.get(index / 64) >> (index % 64) & 1 == 1
    }

    /// Set the flag, and return whether it was set already.
    #[inline]
    pub(crate) fn set(&mut self, index: usize) -> bool {
        let word = self.0.entry(index / 64);
        let was = *word >> (index % 64) & 1 == 1;
        *word |= 1 << (index % 64);
        was
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_table_has_a_page_only_where_an_entry_was_written() {
        let mut table = Sparse::<u32, 8>::new(30);
        assert!((0..30).all(|index| table.get(index) == 0));
        assert!(table.pages.iter().all(Option::is_none));
        *table.entry(9) = 7;
        *table.entry(29) = 5;
        assert_eq!((table.get(9), table.get(29), table.get(8)), (7, 5, 0));
        // The last page has the six entries that are left.
        let pages: Vec<_> = (table.pages.iter())
            .map(|page| page.as_ref().map(|page| page.len()))
            .collect();
        assert_eq!(pages, [None, Some(8), None, Some(6)]);
        // The pieces of a range are its entries in order, and each has a
        // page afterwards.
        let mut seen = Vec::new();
        table.each_piece(6..18, |piece| {
            seen.push(piece.to_vec());
            piece.fill(1);
        });
        assert_eq!(seen, [vec![0, 0], vec![0, 7, 0, 0, 0, 0, 0, 0], vec![0, 0]]);
        let all: Vec<u32> = (0..30).map(|index| table.get(index)).collect();
        assert_eq!(all[..6], [0; 6]);
        assert_eq!(all[6..18], [1; 12]);
        assert_eq!(all[18..], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5]);
        table.each_piece(4..4, |_| unreachable!("an empty range has no piece"));
    }

    #[test]
    #[should_panic]
    fn an_entry_past_the_last_is_not_read() {
        Sparse::<u32, 8>::new(30).get(30);
    }

    #[test]
    #[should_panic]
    fn an_entry_past_the_last_of_a_page_is_not_read() {
        let mut table = Sparse::<u32, 8>::new(30);
        *table.entry(29) = 5;
        table.get(30);
    }

    #[test]
    #[should_panic]
    fn an_entry_past_the_last_is_not_written() {
        *Sparse::<u32, 8>::new(30).entry(30) = 1;
    }

    #[test]
    fn a_cell_is_as_wide_as_a_field_element_until_it_is_narrowed() {
        let mut widths = Widths::new(6);
        assert_eq!(widths.len(), 6);
        assert!((0..6).all(|cell| widths.get(cell) == Widths::FULL));
        widths.set(0, 0);
        widths.narrow(1, 9);
        widths.narrow(1, 12);
        widths.narrow(2, Widths::FULL);
        assert_eq!([widths.get(0), widths.get(1), widths.get(2)], [0, 9, 255]);
        // The cells from the second on but the third of them.
        widths.narrow(4, 3);
        widths.narrow_but(1..6, &[2], 8);
        let all: Vec<u8> = (0..6).map(|cell| widths.get(cell)).collect();
        assert_eq!(all, [0, 8, 8, 255, 3, 8]);
        widths.set(1, Widths::FULL);
        assert_eq!(widths.get(1), Widths::FULL);
        let given = Widths::from(vec![255, 8, 0]);
        assert_eq!([given.get(0), given.get(1), given.get(2)], [255, 8, 0]);
    }

    #[test]
    fn a_table_of_full_widths_has_no_page() {
        let mut widths = Widths::new(10_000);
        widths.set(5_000, Widths::FULL);
        widths.narrow(5_000, Widths::FULL);
        assert!(widths.0.pages.iter().all(Option::is_none));
    }

    #[test]
    fn a_cell_has_the_number_it_was_given() {
        let mut numbered = Numbered::new(3_000);
        assert_eq!(numbered.get(1), None);
        numbered.set(1, 0).unwrap();
        numbered.set(2_999, u32::MAX - 1).unwrap();
        assert_eq!(numbered.get(0), None);
        assert_eq!(numbered.get(1), Some(0));
        assert_eq!(numbered.get(2_999), Some(u32::MAX - 1));
        assert!(numbered.set(0, u32::MAX).is_err());
        assert_eq!(numbered.get(0), None);
        let all: Vec<_> = numbered.numbered().collect();
        assert_eq!(all, [(1, 0), (2_999, u32::MAX - 1)]);
    }

    #[test]
    fn a_cell_is_counted_as_many_times_as_it_was_added() {
        let mut counts = Counts::new(2_000);
        counts.add(7, 2);
        counts.add(1_999, 1);
        counts.add(7, 3);
        assert_eq!([counts.get(7), counts.get(1_999), counts.get(8)], [5, 1, 0]);
    }

    #[test]
    fn a_copy_of_the_flags_is_set_apart_from_them() {
        let mut flags = Flags::new(100_000);
        flags.set(3);
        let mut copy = flags.clone();
        copy.set(70_000);
        flags.set(4);
        assert!(copy.get(3) && copy.get(70_000) && !copy.get(4));
        assert!(flags.get(3) && flags.get(4) && !flags.get(70_000));
    }

    #[test]
    fn a_flag_is_set_once_and_the_others_stay_clear() {
        let mut flags = Flags::new(130);
        for index in [0, 63, 64, 129] {
            assert!(!flags.get(index));
            assert!(!flags.set(index));
            assert!(flags.set(index));
            assert!(flags.get(index));
        }
        for index in [1, 62, 65, 128, 130, 191, 192, 1 << 20] {
            assert!(!flags.get(index));
        }
        // Far apart, on pages of their own.
        let mut flags = Flags::new(100_000);
        assert!(!flags.set(99_999));
        assert!(flags.get(99_999) && !flags.get(99_998) && !flags.get(0));
        assert_eq!(
            flags.0.pages.iter().filter(|page| page.is_some()).count(),
            1
        );
    }
}
