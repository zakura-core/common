//! Differential fuzzing of the post-quantum (Bonsai) transparent code in Common against an
//! independent reference written from ZIP 248, ZIP 273 and ZIP 316.
//!
//! See `README.md` for what each target compares and how to run them.

pub mod build;
pub mod corpus;
pub mod input;
pub mod keys;
pub mod planted;
pub mod production;
pub mod soak;

pub mod reference {
    pub mod address;
    pub mod script;
    pub mod tx;
}

pub mod targets {
    pub mod address;
    pub mod script;
    pub mod spend;
    pub mod wallet;
}
