//! Parallel reductions and thread counts with and without `multicore`.

#[cfg(feature = "multicore")]
pub(crate) use maybe_rayon::current_num_threads;

#[cfg(not(feature = "multicore"))]
pub(crate) fn current_num_threads() -> usize {
    1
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
    I: std::iter::Iterator,
{
    type Item = <Self as std::iter::Iterator>::Item;

    fn the_best_reduce(
        self,
        identity: impl Fn() -> Self::Item + Send + Sync,
        op: impl Fn(Self::Item, Self::Item) -> Self::Item + Send + Sync,
    ) -> Self::Item {
        self.fold(identity(), op)
    }
}
