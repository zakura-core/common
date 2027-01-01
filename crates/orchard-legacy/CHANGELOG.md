# Changelog

All notable public API changes to this support crate will be documented here.

## [Unreleased]

## [8.0.0-alpha.11] - 2026-12-31

### Removed

- Removed the `hinoki-temporary-products` feature. Select `hinoki` instead
  ([#1419](https://github.com/zakura-core/common/pull/1419)).

## [8.0.0-alpha.5] - 2026-12-25

### Added

- Added the `device-prover` feature, which exposes the Halo 2 circuit API and
  Hinoki's gadgets without `std`, for a hardware wallet's prover
  ([#960](https://github.com/zakura-core/common/pull/960)).

## [8.0.0-alpha.4] - 2026-12-23

### Added

- Added the `hinoki` feature, which enables the experimental Hinoki backend
  and the gadgets that delegate hashes to it
  ([#952](https://github.com/zakura-core/common/pull/952)).

## [5.2.0] - 2026-11-04

### Changed

- The `multicore` feature also enables `zakura-reddsa/multicore`
  ([#688](https://github.com/zakura-core/common/pull/688)).

## [4.0.0] - 2026-10-20

### Added

- Added this support crate holding the dependency closure of Orchard's
  legacy backend, selected through `zakura-orchard`'s `backend-halo2`
  feature; depend on `zakura-orchard` rather than on this crate
  ([#591](https://github.com/zakura-core/common/pull/591)).

## Record of Fork

This crate was introduced in Common to hold Orchard's optional legacy dependency
closure. It contains no independent fork of cryptographic code. The reexported
workspace crates retain their own licensing and provenance records. Orchard
consumers select this implementation through `zakura-orchard`'s `backend-halo2`
feature.
