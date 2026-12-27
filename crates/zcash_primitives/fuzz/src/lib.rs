//! Differential fuzzing of the post-quantum (Bonsai) transparent code in Common against an
//! independent reference written from ZIP 248, ZIP 273 and ZIP 316.
//!
//! See `README.md` for what each target compares and how to run them.

pub mod build;
pub mod corpus;
pub mod keys;
pub mod planted;
pub mod production;
pub mod soak;

/// The byte cursor that every generator reads, shared with the model of the shielded bundles.
pub use zakura_pq_model::input;

pub mod reference {
    pub mod address;
    pub mod script;
    pub mod tx;
}

pub mod targets {
    pub mod address;
    pub mod script;
    pub mod spend;
    pub mod v7_envelope;
    pub mod v7_ironwood;
    pub mod wallet;
}
