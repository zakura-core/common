//! Expected results for PQ statements. The test adapters supply public inputs and
//! decoded witness data. These rules never call a circuit checker.
use crate::backend::pasta_curves::pallas::Base as Fp;

mod joinsplit;
mod key_switch;
mod orchard_spend;
mod payment;
#[cfg(feature = "closed-pool-verification")]
mod sapling_withdrawal;

pub(in crate::pq_shielded) use joinsplit::{ReferenceClaim, prf_expand};
pub(in crate::pq_shielded) use key_switch::{authorization, key_switch};
pub(in crate::pq_shielded) use orchard_spend::{Edit as SpendEdit, orchard_spend};
pub(in crate::pq_shielded) use payment::{RequiredAuthority, payment};
#[cfg(feature = "closed-pool-verification")]
pub(in crate::pq_shielded) use sapling_withdrawal::{Holder, sapling_withdrawal};
