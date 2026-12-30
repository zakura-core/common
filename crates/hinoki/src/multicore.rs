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
