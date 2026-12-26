//! Section sizes, and the section roots of one pool.

use thiserror::Error;

use crate::{NodeHash, Pool, PoolMismatch};

/// The size of a section: a section at level `L` holds 2^`L` notes.
///
/// Wallets use [`SectionLevel::PRODUCTION`]. Smaller sections are for tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SectionLevel(u8);

/// A section level outside 1 to 16.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
#[error("the section level must be from 1 to 16, found {0}")]
pub struct SectionLevelError(pub u8);

impl SectionLevel {
    /// The level real section roots use: 65,536 notes to a section.
    pub const PRODUCTION: Self = Self(16);

    /// A level from 1 to 16.
    pub const fn new(level: u8) -> Result<Self, SectionLevelError> {
        if level >= 1 && level <= Self::PRODUCTION.0 {
            Ok(Self(level))
        } else {
            Err(SectionLevelError(level))
        }
    }

    /// The level as a number, which is also the number of siblings in a section path.
    pub const fn get(self) -> u8 {
        self.0
    }

    /// The number of notes in a full section.
    pub const fn notes(self) -> u64 {
        1 << self.0
    }

    /// The section that holds the note at `position`.
    pub const fn section_of(self, position: u32) -> u32 {
        position >> self.0
    }

    /// The number of notes in all sections before this one.
    pub const fn start(self, section: u32) -> u64 {
        (section as u64) << self.0
    }

    /// The index of a note inside its section.
    pub const fn index_in_section(self, position: u32) -> usize {
        // A section has at most 2^16 notes, so the index fits.
        (position & ((1 << self.0) - 1)) as usize
    }
}

/// The root of one section and where the section ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SectionRoot {
    /// The hash of the section's top node.
    pub root: NodeHash,
    /// The height of the block that adds the section's last note. For a partly filled last
    /// section, the height of the last block of the tree. The next section can start in the
    /// same block.
    pub end_height: u32,
}

/// A list of sections that does not describe a tree of the stated size.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum SectionListError {
    /// The section added belongs to another pool.
    #[error(transparent)]
    WrongPool(#[from] PoolMismatch),
    /// The section added has another size.
    #[error("expected section level {expected}, found {found}")]
    WrongSectionLevel {
        /// The level of the sections in the list.
        expected: u8,
        /// The level of the section given.
        found: u8,
    },
    /// The pool's tree cannot hold this many notes.
    #[error("{0} notes do not fit in the tree")]
    TooManyNotes(u64),
    /// The number of sections does not follow from the number of notes.
    #[error("expected {expected} sections for the note count, found {found}")]
    WrongSectionCount {
        /// The number of sections the notes fill, with a partly filled one counted.
        expected: u64,
        /// The number of sections listed.
        found: u64,
    },
    /// A section ends before the one in front of it, or not after a block at which it was still
    /// partly filled.
    #[error("the end height of section {0} is too low to follow the last known one")]
    EndHeightsDecrease(u32),
    /// The section added is not the one after the last full section.
    #[error("expected section {expected} to be added next, found {found}")]
    NotNextSection {
        /// The number of full sections so far, which is the section to add next.
        expected: u32,
        /// The section given.
        found: u32,
    },
}

/// The number of sections that `notes` notes fill, with a partly filled one counted.
pub(crate) fn section_count(
    pool: Pool,
    level: SectionLevel,
    notes: u64,
) -> Result<u64, SectionListError> {
    if notes > pool.capacity() {
        return Err(SectionListError::TooManyNotes(notes));
    }
    Ok(notes.div_ceil(level.notes()))
}

/// Check the shape and order of a section list without authenticating its roots.
pub fn validate_sections(
    pool: Pool,
    level: SectionLevel,
    notes: u64,
    sections: &[SectionRoot],
) -> Result<(), SectionListError> {
    let expected = section_count(pool, level, notes)?;
    let found = sections.len() as u64;
    if found != expected {
        return Err(SectionListError::WrongSectionCount { expected, found });
    }
    for (index, pair) in (1u32..).zip(sections.windows(2)) {
        if pair[1].end_height < pair[0].end_height {
            return Err(SectionListError::EndHeightsDecrease(index));
        }
    }
    Ok(())
}
