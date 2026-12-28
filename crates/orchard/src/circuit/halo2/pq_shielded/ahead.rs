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
///
/// Two things keep that from happening, and from going unseen if it does:
///
/// * The value is made [off the pool](hinoki::off_the_pool), so no binary
///   circuit builder that makes it shares work out, whatever was asked of
///   the builder.
/// * [`Self::take`] panics, where it would wait for ever, if the thread
///   that asks is the one that is making the value. That is only possible
///   if what makes the value used the pool in a way of its own.
pub(crate) struct Early<T, F> {
    make: std::sync::Mutex<Option<F>>,
    /// The value, and the thread that makes or made it.
    made: std::sync::Mutex<(Option<T>, Option<std::thread::ThreadId>)>,
    done: std::sync::Condvar,
}

impl<T, F: FnOnce() -> T> Early<T, F> {
    pub(crate) fn new(make: F) -> Self {
        Self {
            make: std::sync::Mutex::new(Some(make)),
            made: std::sync::Mutex::new((None, None)),
            done: std::sync::Condvar::new(),
        }
    }

    /// Make the value, unless a thread has started to.
    pub(crate) fn run(&self) {
        let make = {
            let mut make = self.make.lock().expect("no panic with the lock");
            let make = make.take();
            if make.is_some() {
                // Said before the lock goes, so that whoever finds the
                // function gone finds who has it.
                self.made.lock().expect("no panic with the lock").1 =
                    Some(std::thread::current().id());
            }
            make
        };
        if let Some(make) = make {
            let value = hinoki::off_the_pool(make);
            self.made.lock().expect("no panic with the lock").0 = Some(value);
            self.done.notify_all();
        }
    }

    /// The value. The thread that makes it waits for no worker of the pool,
    /// only for threads that need none themselves, so waiting for it here
    /// ends.
    ///
    /// # Panics
    ///
    /// Panics if this thread is the one that is making the value: it took
    /// up this work while it waited for the thread pool, and the value
    /// would never be made.
    pub(crate) fn take(&self) -> T {
        self.run();
        let mut made = self.made.lock().expect("no panic with the lock");
        loop {
            if let Some(value) = made.0.take() {
                return value;
            }
            if made.1 == Some(std::thread::current().id()) {
                // Not with the lock: the value is still made and kept.
                drop(made);
                panic!(
                    "a part of a binary circuit is waited for by the thread that is making it: \
                     what makes it used the thread pool, and has to keep off it"
                );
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

#[cfg(test)]
mod tests {
    use alloc::{boxed::Box, string::String, sync::Arc};
    use std::{
        panic::{AssertUnwindSafe, catch_unwind},
        sync::{Condvar, Mutex, mpsc},
        thread::{ThreadId, current},
        time::Duration,
    };

    use super::Early;

    /// Something that happens once, and can be waited for.
    #[derive(Default)]
    struct Event(Mutex<bool>, Condvar);

    impl Event {
        fn happen(&self) {
            *self.0.lock().unwrap() = true;
            self.1.notify_all();
        }

        /// Wait for it, and no longer than a test may take.
        fn wait(&self) {
            let happened = self.0.lock().unwrap();
            let (happened, _) = (self.1)
                .wait_timeout_while(happened, Duration::from_secs(60), |happened| !*happened)
                .unwrap();
            assert!(*happened, "the test is not in the order it forces");
        }
    }

    /// A value that is waited for as [`Early`] once waited: what makes it
    /// may use the pool, and whoever asks waits whatever thread it is on.
    /// It gives up after `patience`, where the wait would not end.
    struct Unguarded {
        make: Mutex<Option<Make>>,
        made: Mutex<Option<u32>>,
        done: Condvar,
        patience: Duration,
    }

    impl Unguarded {
        fn run(&self) {
            let make = self.make.lock().unwrap().take().expect("it is made once");
            let value = make();
            *self.made.lock().unwrap() = Some(value);
            self.done.notify_all();
        }

        fn take(&self) -> Option<u32> {
            let made = self.made.lock().unwrap();
            let (mut made, _) = (self.done)
                .wait_timeout_while(made, self.patience, |made| made.is_none())
                .unwrap();
            made.take()
        }
    }

    /// What makes the value in [`asked_while_made`]. It uses the pool.
    type Make = Box<dyn FnOnce() -> u32 + Send + Sync>;
    /// What runs the making of the value, and what asks for the value.
    type Parts<R> = (
        Box<dyn Fn() + Send + Sync>,
        Box<dyn Fn() -> R + Send + Sync>,
    );

    /// Bring about, in order and every time, what left a key build waiting
    /// for itself: a worker of the pool that is making a value waits for
    /// the pool, and takes up the work that asks for that value.
    ///
    /// `value` is given what makes the value, and returns what runs that
    /// and what asks for the value. Returns what the asking returned, and
    /// whether it ran on the thread that was making the value.
    fn asked_while_made<R: Send + 'static>(
        value: impl FnOnce(Make) -> Parts<R> + Send + 'static,
    ) -> (R, bool) {
        let (done, result) = mpsc::channel();
        // A thread of its own, to give up on here if it never ends.
        std::thread::spawn(move || {
            let pool = maybe_rayon::ThreadPoolBuilder::new()
                .num_threads(3)
                .build()
                .expect("a pool of three workers");
            // The second half of the maker's work was taken by another
            // worker; the value was asked for; the asking is over.
            let events = Arc::new([Event::default(), Event::default(), Event::default()]);
            let maker = Arc::new(Mutex::new(None::<ThreadId>));
            let make: Make = {
                let (events, maker) = (events.clone(), maker.clone());
                Box::new(move || {
                    let [taken, asked, _] = &*events;
                    *maker.lock().unwrap() = Some(current().id());
                    maybe_rayon::join(
                        // Until the third worker has the other half.
                        || taken.wait(),
                        // The other half lasts until the value was asked
                        // for. The maker waits for it, and takes up what
                        // work there is.
                        || {
                            taken.happen();
                            asked.wait();
                        },
                    );
                    7
                })
            };
            let (run, ask) = value(make);
            let [taken, asked, over] = &*events;
            let answer = pool.install(|| {
                let mut answer = None;
                maybe_rayon::scope(|scope| {
                    // This worker does not take the work back: it waits
                    // below without looking for any. So another makes the
                    // value.
                    scope.spawn(|_| run());
                    taken.wait();
                    // The only work to take up is the second closure here,
                    // and the only worker without work is the maker.
                    maybe_rayon::join(
                        || over.wait(),
                        || {
                            let on_maker = *maker.lock().unwrap() == Some(current().id());
                            let asked_for = ask();
                            answer = Some((asked_for, on_maker));
                            asked.happen();
                            over.happen();
                        },
                    );
                });
                answer.expect("the value was asked for")
            });
            let _ = done.send(answer);
        });
        result
            .recv_timeout(Duration::from_secs(120))
            .expect("the test ends")
    }

    /// The fault itself, as it was: whoever asks waits on the thread that
    /// is making the value, and the value is not made while it waits.
    #[test]
    fn a_wait_on_the_thread_that_makes_the_value_does_not_end() {
        let value = Arc::new(Unguarded {
            make: Mutex::new(None),
            made: Mutex::new(None),
            done: Condvar::new(),
            patience: Duration::from_millis(500),
        });
        let (made, asked, kept) = (value.clone(), value.clone(), value.clone());
        let (answer, on_maker) = asked_while_made(move |make| {
            *kept.make.lock().unwrap() = Some(make);
            (Box::new(move || made.run()), Box::new(move || asked.take()))
        });
        assert!(on_maker);
        // It gave up. Without the patience it would wait for ever.
        assert_eq!(answer, None);
        // The value is made once the asking is over.
        assert_eq!(value.take(), Some(7));
    }

    /// An [`Early`] that is asked for on the thread that is making it says
    /// so in place of waiting. Only a value whose making uses the pool in
    /// a way of its own, as here, can come to this: the builders of a
    /// binary circuit are kept off the pool while it is made.
    #[test]
    fn an_early_value_asked_for_by_its_maker_is_refused_and_not_waited_for() {
        let kept = Arc::new(Mutex::new(None));
        let early = kept.clone();
        let (answer, on_maker) = asked_while_made(move |make| {
            let early = Arc::new(Early::new(make));
            *kept.lock().unwrap() = Some(early.clone());
            let asked = early.clone();
            (
                Box::new(move || early.run()),
                Box::new(move || catch_unwind(AssertUnwindSafe(|| asked.take()))),
            )
        });
        assert!(on_maker);
        let refused = answer.expect_err("the maker cannot wait for itself");
        let said = refused.downcast_ref::<String>().map(String::as_str);
        let said = said.or(refused.downcast_ref::<&str>().copied()).unwrap();
        assert!(
            said.contains("waited for by the thread that is making it"),
            "{said}"
        );
        // The value is made all the same, for whoever asks next.
        let early = early.lock().unwrap().take().unwrap();
        assert_eq!(early.take(), 7);
    }

    /// What makes an [`Early`] value is kept off the pool, on a thread of
    /// its own and on a worker of the pool, and only while it is made.
    #[test]
    fn an_early_value_is_made_off_the_pool() {
        assert!(!hinoki::is_off_the_pool());
        let early = Early::new(hinoki::is_off_the_pool);
        assert!(early.take());
        assert!(!hinoki::is_off_the_pool());
        let pool = maybe_rayon::ThreadPoolBuilder::new()
            .num_threads(2)
            .build()
            .expect("a pool of two workers");
        let early = Early::new(hinoki::is_off_the_pool);
        let (taken, ()) = pool.install(|| maybe_rayon::join(|| early.take(), || early.run()));
        assert!(taken && !pool.install(hinoki::is_off_the_pool));
    }
}
