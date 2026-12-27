# Changelog

All notable changes to this crate will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this crate adheres to Rust's notion of
[Semantic Versioning](https://semver.org/spec/v2.0.0.html). Entries describe
the crate's public API and observable behavior from a consumer's perspective;
internal implementation details are not tracked here.

## [Unreleased]

## [8.0.0-alpha.8] - 2026-12-26

### Added

- Share recovery tree hashes, resumable frontiers and checked section files
  across Sapling, Orchard and Ironwood
  ([#1098](https://github.com/zakura-core/common/pull/1098)).

## Record of Fork

Common extracted the shared tree and section file code from
[`zakura-recovery-tree` in wallet-libraries](https://github.com/zakura-core/wallet-libraries/tree/43b3b7fa863c9cb342134c12771af99473d77f9c/zakura/recovery-tree)
in [the initial import](https://github.com/zakura-core/common/commit/063233e1a005a68c761aac13560b3d71d5b4c29e).
The wallet continues to own path construction and storage.
