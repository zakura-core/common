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
        fn par_chunks_exact(&self, size: usize) -> core::slice::ChunksExact<'_, T>;
    }

    impl<T> ParallelSlice<T> for [T] {
        fn par_chunks_exact(&self, size: usize) -> core::slice::ChunksExact<'_, T> {
            self.chunks_exact(size)
        }
    }
}

#[cfg(not(feature = "multicore"))]
pub(crate) fn current_num_threads() -> usize {
    1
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
