//! Iteration, reductions and thread counts with and without `multicore`.

#[cfg(feature = "multicore")]
pub(crate) use maybe_rayon::{current_num_threads, join, prelude};

// Cargo unifies `maybe-rayon/threads` across the dependency graph. A sibling
// crate can enable it even in a serial Hinoki build. Keep the iterators here
// and the reduction below under the same feature flag.
#[cfg(not(feature = "multicore"))]
pub(crate) mod prelude {
    pub(crate) trait IntoParallelIterator: IntoIterator + Sized {
        fn into_par_iter(self) -> Self::IntoIter {
            self.into_iter()
        }
    }

    impl<I: IntoIterator> IntoParallelIterator for I {}

    pub(crate) trait ParallelSlice<T> {
        fn par_chunks(&self, size: usize) -> core::slice::Chunks<'_, T>;
        fn par_chunks_exact(&self, size: usize) -> core::slice::ChunksExact<'_, T>;
    }

    impl<T> ParallelSlice<T> for [T] {
        fn par_chunks(&self, size: usize) -> core::slice::Chunks<'_, T> {
            self.chunks(size)
        }

        fn par_chunks_exact(&self, size: usize) -> core::slice::ChunksExact<'_, T> {
            self.chunks_exact(size)
        }
    }

    pub(crate) trait ParallelSliceMut<T> {
        fn par_chunks_mut(&mut self, size: usize) -> core::slice::ChunksMut<'_, T>;
    }

    impl<T> ParallelSliceMut<T> for [T] {
        fn par_chunks_mut(&mut self, size: usize) -> core::slice::ChunksMut<'_, T> {
            self.chunks_mut(size)
        }
    }
}

#[cfg(not(feature = "multicore"))]
pub(crate) fn current_num_threads() -> usize {
    1
}

#[cfg(all(feature = "multicore", feature = "std"))]
pub(crate) use maybe_rayon::scope;

/// Where [`scope`] runs what it is given to run beside the rest.
#[cfg(all(not(feature = "multicore"), feature = "std"))]
pub(crate) struct Scope;

#[cfg(all(not(feature = "multicore"), feature = "std"))]
impl Scope {
    /// Runs `body` now, where the parallel version may run it beside what
    /// follows.
    pub(crate) fn spawn(&self, body: impl FnOnce(&Self)) {
        body(self)
    }
}

/// Runs `op`, and returns once everything it gave its [`Scope`] to run has
/// run too.
#[cfg(all(not(feature = "multicore"), feature = "std"))]
pub(crate) fn scope<R>(op: impl FnOnce(&Scope) -> R) -> R {
    op(&Scope)
}

/// Runs `a` and then `b`, where the parallel version may run both at once.
#[cfg(not(feature = "multicore"))]
pub(crate) fn join<A, B>(a: impl FnOnce() -> A, b: impl FnOnce() -> B) -> (A, B) {
    (a(), b())
}

/// Reduces with `rayon` when the `multicore` feature is enabled, and with
/// `std::iter` otherwise.
pub(crate) trait TheBestReduce {
    type Item;

    /// Combines the best of `std::iter` and `rayon` reductions. An empty input
    /// reduces to the identity with either one.
    fn the_best_reduce(
        self,
        identity: impl Fn() -> Self::Item + Send + Sync,
        op: impl Fn(Self::Item, Self::Item) -> Self::Item + Send + Sync,
    ) -> Self::Item;
}

#[cfg(feature = "multicore")]
impl<I> TheBestReduce for I
where
    I: maybe_rayon::iter::ParallelIterator,
{
    type Item = <Self as maybe_rayon::iter::ParallelIterator>::Item;

    fn the_best_reduce(
        self,
        identity: impl Fn() -> Self::Item + Send + Sync,
        op: impl Fn(Self::Item, Self::Item) -> Self::Item + Send + Sync,
    ) -> Self::Item {
        self.reduce(identity, op)
    }
}

#[cfg(not(feature = "multicore"))]
impl<I> TheBestReduce for I
where
    I: core::iter::Iterator,
{
    type Item = <Self as core::iter::Iterator>::Item;

    fn the_best_reduce(
        self,
        identity: impl Fn() -> Self::Item + Send + Sync,
        op: impl Fn(Self::Item, Self::Item) -> Self::Item + Send + Sync,
    ) -> Self::Item {
        self.fold(identity(), op)
    }
}

/// Fills `values` with `len` copies of `value`, written by all workers when
/// there are enough of them to matter. The table keeps its allocation if
/// that holds `len`, so that a table as large as one just finished touches
/// no fresh memory.
///
/// `vec![value; len]` writes on the calling thread, or leaves the pages of a
/// zeroed table to whichever thread reads them first, which for a table that
/// a serial walk fills is the calling thread again. On Linux the first
/// touch of each fresh page is most of the cost of such a table.
#[cfg(feature = "std")]
#[allow(unsafe_code)]
pub(crate) fn refill<T: Copy + Send + Sync>(values: &mut alloc::vec::Vec<T>, value: T, len: usize) {
    values.clear();
    values.reserve_exact(len);
    #[cfg(feature = "multicore")]
    {
        use maybe_rayon::prelude::*;
        // A worker's share is a few pages at least.
        const PER_TASK: usize = 1 << 12;
        if len >= 16 * PER_TASK && current_num_threads() > 1 {
            values.spare_capacity_mut()[..len]
                .par_chunks_mut(PER_TASK)
                .for_each(|chunk| {
                    for slot in chunk {
                        slot.write(value);
                    }
                });
            // SAFETY: the loop above wrote each of the first `len` elements,
            // which the capacity holds.
            unsafe { values.set_len(len) };
            return;
        }
    }
    values.resize(len, value);
}
