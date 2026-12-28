//! Building the blocks of a binary circuit ahead, on threads of their own.
//!
//! A key's build is as long as the longest chain of work in it, which for
//! most keys is the binary circuit: one thread that builds each kind of
//! block and then copies it. With a list of the kinds, they are built
//! beside it from the start, and the circuit copies them all.

#[cfg(test)]
use alloc::vec::Vec;

use hinoki::{BinaryCircuitBuilder, BlockBody, PrebuiltBlock, PrebuiltBlocks};

/// How many threads build the blocks of a list. Two build them as soon as
/// the circuit can copy them, on the machines this was measured on, and
/// more take the pool's cores for no shorter a build.
const BLOCK_THREADS: usize = 3;

/// A builder of a part of a binary circuit that copies `blocks`.
///
/// A binary circuit waits for a part in an [`Early`], so the part is
/// built off the pool, as [`Early::take`] needs of it.
pub(crate) fn part_builder(blocks: &PrebuiltBlocks) -> BinaryCircuitBuilder {
    (BinaryCircuitBuilder::new().with_constant_folding())
        .with_prebuilt_blocks(blocks)
        .off_the_pool()
}

/// Announce the blocks of `list` to `blocks`, for builders that were given
/// `blocks` to copy. `bodies` are the functions that a list names by their
/// place, and `builder` gives a new builder with the options of the
/// circuit's. Each block is given to `announced` as soon as it is
/// announced, to be built on a thread of the caller's, and only there: its
/// builder needs no worker of the pool.
///
/// `list` is what [`block_list`] made. A block of it that the circuit never
/// comes to is built for nothing, and one that is not in it is built where
/// the circuit comes to it. The circuit is the same either way.
pub(crate) fn announce(
    blocks: &PrebuiltBlocks,
    mut list: &[u8],
    bodies: &[BlockBody],
    builder: impl Fn() -> BinaryCircuitBuilder,
    announced: &mut dyn FnMut(PrebuiltBlock),
) {
    while let Some((&body, rest)) = list.split_first() {
        let Some((length, rest)) = rest.split_first_chunk() else {
            break;
        };
        let Some((form, rest)) = rest.split_at_checked(u32::from_le_bytes(*length) as usize) else {
            break;
        };
        list = rest;
        if let Some(&body) = bodies.get(usize::from(body))
            && let Some(block) = blocks.announce(builder(), body, form)
        {
            announced(block);
        }
    }
}

/// The list of the blocks that builders built, from the record of each, in
/// the order of `records` and in each in the order that its builder came
/// to them. For each block it has its function's place in `bodies`, the
/// length of its form in four bytes, and the form.
///
/// The threads that build the blocks ahead take them in the order of the
/// list, so the order is part of how long a key takes. A builder comes to
/// its blocks in the same order every time, so the list does not depend on
/// which thread was first to build one.
#[cfg(test)]
pub(crate) fn block_list(records: &[&PrebuiltBlocks], bodies: &[BlockBody]) -> Vec<u8> {
    let mut blocks: Vec<Vec<u8>> = Vec::new();
    for (body, form) in records.iter().flat_map(|record| record.built()) {
        let place = (bodies.iter())
            .position(|&known| core::ptr::fn_addr_eq(known, body))
            .expect("add the function of this block to the functions of its circuit");
        let mut block = alloc::vec![place as u8];
        block.extend((form.len() as u32).to_le_bytes());
        block.extend(form);
        // Two builders may build a block of one kind. It is built ahead once.
        if !blocks.contains(&block) {
            blocks.push(block);
        }
    }
    blocks.concat()
}

/// The blocks to build ahead, as a thread announces them and others take
/// them to build.
#[derive(Default)]
pub(crate) struct Ahead {
    /// The blocks that no thread has taken, and whether all are announced.
    blocks: std::sync::Mutex<(std::collections::VecDeque<hinoki::PrebuiltBlock>, bool)>,
    changed: std::sync::Condvar,
}

impl Ahead {
    /// Announce the blocks on a thread of `scope`, which gives `announce`
    /// what takes each block, and build them on others, from now. On a
    /// machine of one processor no block is announced.
    ///
    /// A thread of its own starts at once. The pool takes up a task when
    /// one of its workers next looks for work, which can be a tenth of a
    /// second into a build.
    pub(crate) fn build_on<'scope>(
        &'scope self,
        scope: &'scope std::thread::Scope<'scope, '_>,
        announce: impl FnOnce(&mut dyn FnMut(PrebuiltBlock)) + Send + 'scope,
    ) {
        // On one processor nothing is built beside anything, and a block
        // built ahead is only built by another thread and then copied. So
        // none is announced there, and the circuit builds each where it
        // comes to it.
        if std::thread::available_parallelism().is_ok_and(|n| n.get() == 1) {
            drop(self.all_on_drop());
            return;
        }
        scope.spawn(move || {
            let _all = self.all_on_drop();
            announce(&mut |block| self.push(block));
        });
        for _ in 0..BLOCK_THREADS {
            scope.spawn(|| {
                while let Some(block) = self.next() {
                    block.build();
                }
            });
        }
    }

    fn push(&self, block: hinoki::PrebuiltBlock) {
        let mut blocks = self.blocks.lock().expect("no panic with the lock");
        blocks.0.push_back(block);
        self.changed.notify_all();
    }

    /// Say that all blocks are announced when what this returns is
    /// dropped, which it also is if announcing them panics.
    fn all_on_drop(&self) -> impl Drop + '_ {
        struct All<'a>(&'a Ahead);
        impl Drop for All<'_> {
            fn drop(&mut self) {
                // A waiting thread must wake even if another panicked.
                let mut blocks =
                    (self.0.blocks.lock()).unwrap_or_else(|poisoned| poisoned.into_inner());
                blocks.1 = true;
                self.0.changed.notify_all();
            }
        }
        All(self)
    }

    /// The next block to build, waiting for one to be announced. `None`
    /// when all are announced and taken.
    fn next(&self) -> Option<hinoki::PrebuiltBlock> {
        let mut blocks = self.blocks.lock().expect("no panic with the lock");
        loop {
            if let Some(block) = blocks.0.pop_front() {
                return Some(block);
            }
            if blocks.1 {
                return None;
            }
            blocks = self.changed.wait(blocks).expect("no panic with the lock");
        }
    }

    /// Wait until all blocks are announced. The thread that announces them
    /// waits on nothing, so this ends.
    pub(crate) fn wait(&self) {
        let mut blocks = self.blocks.lock().expect("no panic with the lock");
        while !blocks.1 {
            blocks = self.changed.wait(blocks).expect("no panic with the lock");
        }
    }
}

/// A value that another thread makes while this one goes on, and this one
/// makes itself if no other has started when it asks.
///
/// What makes the value has to keep off the thread pool, also where it
/// runs on a worker of the pool. A worker that waits for the pool takes up
/// other work of the pool meanwhile. That can be the work that asks for
/// this value: it then waits, on the worker that is making the value, for
/// that worker to go on, which it never does.
pub(crate) struct Early<T, F> {
    make: std::sync::Mutex<Option<F>>,
    made: std::sync::Mutex<Option<T>>,
    done: std::sync::Condvar,
}

impl<T, F: FnOnce() -> T> Early<T, F> {
    pub(crate) fn new(make: F) -> Self {
        Self {
            make: std::sync::Mutex::new(Some(make)),
            made: std::sync::Mutex::new(None),
            done: std::sync::Condvar::new(),
        }
    }

    /// Make the value, unless a thread has started to.
    pub(crate) fn run(&self) {
        let make = self.make.lock().expect("no panic with the lock").take();
        if let Some(make) = make {
            let value = make();
            *self.made.lock().expect("no panic with the lock") = Some(value);
            self.done.notify_all();
        }
    }

    /// The value. The thread that makes it waits for no worker of the pool,
    /// only for threads that need none themselves, so waiting for it here
    /// ends.
    pub(crate) fn take(&self) -> T {
        self.run();
        let mut made = self.made.lock().expect("no panic with the lock");
        loop {
            if let Some(value) = made.take() {
                return value;
            }
            made = self.done.wait(made).expect("no panic with the lock");
        }
    }
}

/// What `build` gives each of `builds` times, built one at a time in a pool
/// of three workers. A build that never ends is reported here in place of
/// being waited for.
///
/// A part of a binary circuit that is waited for with a condition variable
/// has to keep off the pool ([`Early`]). One that does not can leave the
/// first key of a process waiting for itself, about one time in three when
/// no block is made ahead and nothing else runs. So a test that builds a
/// key with this finds such a fault when it is run alone, and seldom among
/// other tests.
#[cfg(test)]
pub(crate) fn built_in_a_small_pool<T: Send + 'static>(
    builds: usize,
    build: impl Fn() -> T + Send + Sync + 'static,
) -> Vec<T> {
    use std::{sync::mpsc, time::Duration};

    let (built, all) = mpsc::channel();
    // A thread of its own, to give up on here if it never ends.
    std::thread::spawn(move || {
        let pool = maybe_rayon::ThreadPoolBuilder::new()
            .num_threads(3)
            .build()
            .expect("a pool of three workers");
        for _ in 0..builds {
            // Nobody listens if the wait below has given up.
            let _ = built.send(pool.install(&build));
        }
    });
    (0..builds)
        .map(|build| {
            all.recv_timeout(Duration::from_secs(120))
                .unwrap_or_else(|_| panic!("build {build} of a key never ended"))
        })
        .collect()
}
