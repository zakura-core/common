//! Authorization of the transparent inputs of a transaction that spend post-quantum (PQ)
//! outputs, including one authorization for several inputs that spend one output script.
//!
//! Grouped authorization prototypes a follow-up to [ZIP 248] that its authors have not
//! agreed to. In a v7 transaction, inputs whose previous output scripts are the same PQ
//! script, byte for byte, and whose sequence numbers are equal may form a group
//! ([`TransparentSigningMode::Group`]). The group's first input reveals the committed
//! script and its arguments once, and every other input of the group has an empty
//! `scriptSig`. The revealed script runs once, with every signature check using one
//! message that commits to the transaction and to the positions of all the group's inputs.
//!
//! [`verify_pq_authorization`] is the one entry point for a verifier. It pairs each rule
//! with the digest the rule is for, so a caller cannot run a group under the digest of a
//! single input or the reverse. [`pq_sig_op_counts`] gives the signature-operation count
//! of each input under the same rules, and [`signing`] is the signer's side.
//!
//! The outputs that the inputs spend come from the transaction's transparent authorizing
//! context ([`TransparentAuthorizingContext`]), in input order. The signature digests read
//! the same context, so the scripts that the rules compare and the scripts that the
//! signatures commit to cannot differ. The caller answers for the context describing the
//! outputs that the inputs really spend.
//!
//! # Security argument
//!
//! Names: `G` is a group with positions `p_0 < p_1 < ... < p_k`, and `m(G)` its message,
//! the digest of
//! [`V7SignatureHashes::transparent_group_signature_hash`]:
//! `BLAKE2b-256("ZcashSigHash_v7_", 0x01 || txid_digest || amounts_sig_digest ||
//! scriptpubkeys_sig_digest || bundleType || bundleVariant || k+1 || p_0 || ... || p_k)`,
//! with the count and each position as two-byte little-endian integers. The message of
//! an input that signs individually at position `i` is the ZIP 248 variant 0 digest
//! `m(i)`, which begins with `0x00` and ends with the input's previous output, value,
//! script, sequence number and position.
//!
//! ## One run is the same as one run per input
//!
//! A PQ spend is evaluated by [`PqOutput::verify_spend`], a deterministic function of
//! exactly these: the output's scheme and commitment, the network, the permitted hash
//! types, the bytes of the `scriptSig` (the arguments, the revealed script, and the
//! budget of signature checks, which is the `scriptSig`'s length divided by the
//! signature length), the message each signature check is given, the transaction's lock
//! time, and whether the input's sequence number is final. A PQ script has no other view
//! of the transaction: `OP_CHECKLOCKTIMEVERIFY` reads the last two, and the checking
//! opcodes read the message.
//!
//! Suppose the script were run once for each input of `G`. Every run would have the same
//! output (the scripts are equal bytes, checked here), the same `scriptSig` (the first
//! input's, the only one the group has), the same message `m(G)` (it does not name the
//! input being checked), the same lock time (it is the transaction's) and the same
//! finality (the sequence numbers are equal, checked by
//! [`transparent_input_groups`](super::v7::transparent_input_groups)). Equal inputs to a
//! deterministic function give equal results, so one run decides them all.
//!
//! ## A signature cannot move
//!
//! A signature verifies only for the message it was made for (the unforgeability of
//! SLH-DSA), under a key the output commits to, in a context that names the network,
//! format and scheme. So it is enough that the messages differ, which holds unless
//! BLAKE2b-256 collides:
//!
//! - **Between an individual spend and a group**, in either direction: `m(i)` begins
//!   with `sighashVariant = 0x00` and `m(G)` with `0x01`. Before v7 the digest is the
//!   ZIP 244 one, under another personalization.
//! - **Between two groups, to a superset, a subset or a reordering**: the final field
//!   differs. It is the count followed by the positions, so two lists of positions give
//!   equal fields only if they are the same list. A reordering has no message at all:
//!   the digest is refused unless the positions strictly increase, and the positions a
//!   verifier uses are derived from the signing modes in input order, not supplied.
//! - **To another transaction**: `txid_digest` differs when any effect of the
//!   transaction does (inputs, sequence numbers, outputs, lock time, expiry, shielded
//!   parts, value deltas), and the two spent-output digests differ when the value or
//!   script of any spent output does.
//!
//! The signing mode of an input is authorizing data, outside `txid_digest`. Changing it
//! changes which message is checked, never what a signature commits to: regrouping the
//! inputs of a signed transaction makes each affected signature fail, by the cases
//! above.
//!
//! Each signature must also name `SIGHASH_ALL` ([`SignedHashTypes::AllOnly`]), so the
//! hash type byte cannot be changed either.
//!
//! ## A covered input is accepted only if its group's run succeeded
//!
//! A covered input has an empty `scriptSig`, which a verifier that knows nothing of
//! groups could accept. Three code paths prevent that:
//!
//! 1. **The decode gate.** [`Transaction::read`](super::Transaction::read) and
//!    [`TransactionData::read`] reject any transaction with an input in a group. Only
//!    [`GroupedAuthorization::Accepted`](super::v7::GroupedAuthorization::Accepted)
//!    decodes one, and decoding then enforces the rules a transaction decides by itself:
//!    valid pointers, two or more inputs, a non-empty `scriptSig` on the first input and
//!    empty ones on the others, equal sequence numbers.
//! 2. **The digest refusals.** The digest of a single input is refused for an input in
//!    a group ([`SighashError::InputInGroup`]), and the group digest is refused for
//!    positions that are not exactly a declared group ([`SighashError::UndeclaredGroup`]).
//!    This is defence in depth: it reaches only a script that checks a signature.
//! 3. **This entry point.** [`verify_pq_authorization`] derives the groups again from
//!    the transaction it is given, rejects a group unless every one of its scripts is
//!    the first input's and that script is a defined PQ output, and builds its report
//!    only after every run has returned true. So an input is reported as
//!    [`PqInputAuthorization::Group`] only when its group's single run succeeded in the
//!    same call, and an input reported as [`PqInputAuthorization::NotPq`] is in no
//!    group. Any failure fails the whole call, and no report is returned.
//!
//! A verifier that accepts groups at decoding must therefore call
//! [`verify_pq_authorization`] on every transaction with transparent inputs, accept a
//! transaction only if it returns `Ok`, and run its own script verification on exactly
//! the inputs reported as `NotPq`. A covered input that is passed to
//! [`PqOutput::verify_spend`] by itself fails, because an empty `scriptSig` reveals no
//! script, and one passed to the legacy evaluator fails under `zcash_script`'s
//! `Flags::PqOutputs`, which refuses every script in the PQ namespace.
//!
//! ## What is not claimed
//!
//! - A node that does not opt in rejects these transactions at decoding. Whether groups
//!   are in force at a height is a rule of the node, not of this library.
//! - Groups across different scripts, such as two addresses of one wallet, are out of
//!   scope: nothing is shared between scripts, and each needs its own authorization.
//! - The committed script is the receiver's choice. A script that checks no signature
//!   authorizes its group as easily as it authorizes a single input.
//! - Fees and block limits are not defined here. [`pq_sig_op_counts`] only reports
//!   counts.
//! - This is a prototype of a proposed extension to ZIP 248, not an accepted rule.
//!
//! [ZIP 248]: https://zips.z.cash/zip-0248
//! [`TransparentSigningMode::Group`]: super::v7::TransparentSigningMode::Group

use alloc::vec::Vec;
use core::fmt;

use ::sapling::bundle::GrothProofBytes;
use ::transparent::{
    address::Script,
    bundle::{Bundle, TxIn},
    pq::output::{self, PqOutput, SignedHashTypes},
    sighash::{
        SIGHASH_ALL, SIGHASH_MASK, SIGHASH_SINGLE, SighashType,
        SignableInput as TransparentSignableInput, TransparentAuthorizingContext,
    },
};
use zcash_protocol::{consensus::NetworkType, value::Zatoshis};
use zcash_script::{
    interpreter::{CallbackTransactionSignatureChecker, SighashCalculator},
    script::Code,
    signature::HashType,
};

use super::{
    Authorization, TransactionData, TxIdDigester, TxVersion,
    sighash::{
        SighashError, SignableInput, V7SignatureHashes, pq_signed_hash_types, signature_hash,
    },
    v7::{TransparentGroupError, TransparentInputGroup, transparent_input_groups_of},
};

pub mod signing;

#[cfg(all(test, feature = "std"))]
std::thread_local! {
    /// The number of message digests given to signature checks on this thread. Each is
    /// followed by one signature verification.
    pub(super) static DIGESTS_GIVEN_TO_SIGNATURE_CHECKS: core::cell::Cell<usize> =
        const { core::cell::Cell::new(0) };
}

/// Records that a signature check was given a message digest.
#[cfg(all(test, feature = "std"))]
fn count_digest_given() {
    DIGESTS_GIVEN_TO_SIGNATURE_CHECKS.with(|count| count.set(count.get() + 1));
}

/// Records that a signature check was given a message digest. Only tests count them.
#[cfg(not(all(test, feature = "std")))]
fn count_digest_given() {}

/// How the PQ rules authorize one transparent input, as [`verify_pq_authorization`]
/// reports it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PqInputAuthorization {
    /// The input does not spend a PQ output, so the PQ rules say nothing about it and
    /// the caller's own script verification decides. It signs individually: an input
    /// that does not spend a PQ output is never in a group.
    NotPq,
    /// The input spends a PQ output and its own `scriptSig` authorizes it: the revealed
    /// script ran with the digest of this input and returned true.
    Individual,
    /// The input spends a PQ output and is in a group whose single run returned true in
    /// the same call. A group's first input is reported with its own position.
    Group {
        /// The position of the group's first input, whose `scriptSig` authorizes the
        /// group.
        first: usize,
    },
}

/// Why the run of a revealed PQ script did not authorize its input or group.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpendFailure {
    /// The `scriptSig` does not reveal the committed script, or the script was aborted:
    /// by a signature that does not verify, a hash type that is not permitted, an
    /// unsatisfied lock time, or any other rule of the PQ evaluator.
    Rejected(output::Error),
    /// The script ran to its end and left false.
    EvaluatedFalse,
}

impl fmt::Display for SpendFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Rejected(error) => write!(f, "{error}"),
            Self::EvaluatedFalse => f.write_str("the revealed script evaluated to false"),
        }
    }
}

/// A transaction whose transparent inputs the PQ rules do not authorize.
///
/// Every variant names the input or the group at fault. The first failure found is
/// returned: the rules that need no script run are checked for every group and input
/// first, and then the scripts run in input order.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum PqAuthorizationError {
    /// The groups break a rule that the transaction decides by itself: see
    /// [`TransparentGroupError`].
    InputGroups(TransparentGroupError),
    /// The authorizing context does not describe one previous output for each
    /// transparent input.
    PreviousOutputCount {
        /// The number of transparent inputs.
        inputs: usize,
        /// The number of previous output values supplied.
        amounts: usize,
        /// The number of previous output scripts supplied.
        script_pubkeys: usize,
    },
    /// The input at `position` is covered by the group whose first input is at `first`,
    /// but the output it spends has a different script from the one the first input
    /// spends.
    GroupScriptMismatch {
        /// The position of the covered input.
        position: usize,
        /// The position of its group's first input.
        first: usize,
    },
    /// The inputs of the group whose first input is at `first` spend outputs whose
    /// script is not a PQ output. Only PQ outputs can be authorized as a group.
    GroupNotPqOutput {
        /// The position of the group's first input.
        first: usize,
    },
    /// The input at `position` spends an output in the PQ namespace whose format,
    /// commitment length or scheme is not defined, which nothing can spend.
    UndefinedPqOutput {
        /// The position of the input.
        position: usize,
        /// What is not defined.
        error: output::Error,
    },
    /// The input at `position` spends a PQ output in a transaction of a version before
    /// v5, whose signature digest does not commit to the output being spent.
    PqSpendBeforeV5 {
        /// The position of the input.
        position: usize,
    },
    /// The signature digest could not be computed for the input at `position`, or for
    /// the group whose first input is there.
    Digest {
        /// The position of the input, or of the group's first input.
        position: usize,
        /// Why there is no digest.
        error: SighashError,
    },
    /// The `scriptSig` of the input at `position`, which signs individually, does not
    /// authorize it.
    IndividualSpend {
        /// The position of the input.
        position: usize,
        /// Why the run failed.
        failure: SpendFailure,
    },
    /// The `scriptSig` of the input at `first` does not authorize the group that it is
    /// the first input of. No input of the group is authorized.
    GroupSpend {
        /// The position of the group's first input.
        first: usize,
        /// Why the run failed.
        failure: SpendFailure,
    },
}

impl fmt::Display for PqAuthorizationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InputGroups(error) => write!(f, "{error}"),
            Self::PreviousOutputCount {
                inputs,
                amounts,
                script_pubkeys,
            } => write!(
                f,
                "{inputs} transparent inputs have {amounts} previous output values and \
                 {script_pubkeys} previous output scripts"
            ),
            Self::GroupScriptMismatch { position, first } => write!(
                f,
                "transparent input {position} and its group's first input {first} spend \
                 outputs with different scripts"
            ),
            Self::GroupNotPqOutput { first } => write!(
                f,
                "the group of transparent input {first} does not spend PQ outputs"
            ),
            Self::UndefinedPqOutput { position, error } => write!(
                f,
                "transparent input {position} spends an undefined PQ output: {error}"
            ),
            Self::PqSpendBeforeV5 { position } => write!(
                f,
                "transparent input {position} spends a PQ output in a transaction before v5"
            ),
            Self::Digest { position, error } => write!(
                f,
                "no signature digest for transparent input {position}: {error}"
            ),
            Self::IndividualSpend { position, failure } => write!(
                f,
                "transparent input {position} is not authorized: {failure}"
            ),
            Self::GroupSpend { first, failure } => write!(
                f,
                "the group of transparent input {first} is not authorized: {failure}"
            ),
        }
    }
}

impl core::error::Error for PqAuthorizationError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::InputGroups(error) => Some(error),
            Self::UndefinedPqOutput { error, .. } => Some(error),
            Self::Digest { error, .. } => Some(error),
            Self::IndividualSpend {
                failure: SpendFailure::Rejected(error),
                ..
            }
            | Self::GroupSpend {
                failure: SpendFailure::Rejected(error),
                ..
            } => Some(error),
            _ => None,
        }
    }
}

impl From<TransparentGroupError> for PqAuthorizationError {
    fn from(error: TransparentGroupError) -> Self {
        Self::InputGroups(error)
    }
}

/// What the PQ rules make of one transparent input before any script runs.
#[derive(Clone, Copy, Debug)]
enum InputRole {
    /// The input does not spend a PQ output, and is in no group.
    NotPq,
    /// The input spends this PQ output and signs individually.
    Individual(PqOutput),
    /// The input spends this PQ output and is the first input of the group at this
    /// index of the transaction's groups.
    GroupFirst { output: PqOutput, group: usize },
    /// The input is covered by the group whose first input is at `first`, and spends an
    /// output with the same script as that input.
    Covered { first: usize },
}

/// Applies the rules on the outputs that the inputs spend, which the transaction alone
/// cannot decide, and returns the role of each input.
///
/// `script_pubkeys` are the scripts of the outputs that the inputs spend, one for each
/// input in input order, and `groups` the groups derived from those same inputs, so
/// every position in a group has a script. Returns an error unless:
///
/// - every input that a group covers spends an output whose script equals, byte for
///   byte, the script of the output that the group's first input spends;
/// - that script is a PQ output of a defined format and scheme;
/// - no input spends an output in the PQ namespace that is not defined;
/// - `version` is v5 or later, if any input spends a PQ output.
///
/// The work is linear in the number of inputs and the size of their scripts.
fn input_roles(
    version: TxVersion,
    script_pubkeys: &[Script],
    groups: &[TransparentInputGroup],
) -> Result<Vec<InputRole>, PqAuthorizationError> {
    let mut roles: Vec<Option<InputRole>> = alloc::vec![None; script_pubkeys.len()];
    for (group, input_group) in groups.iter().enumerate() {
        let first = input_group.first();
        // The positions of a group are positions of inputs, and there is one script for
        // each input, so the indexing below is in range.
        let first_script = &script_pubkeys[first];
        for position in input_group.positions().iter().copied() {
            if position == first {
                continue;
            }
            if script_pubkeys[position] != *first_script {
                return Err(PqAuthorizationError::GroupScriptMismatch { position, first });
            }
            roles[position] = Some(InputRole::Covered { first });
        }
        let output = match output::parse_output(&first_script.0) {
            Ok(Some(output)) => output,
            Ok(None) => return Err(PqAuthorizationError::GroupNotPqOutput { first }),
            Err(error) => {
                return Err(PqAuthorizationError::UndefinedPqOutput {
                    position: first,
                    error,
                });
            }
        };
        roles[first] = Some(InputRole::GroupFirst { output, group });
    }
    let spendable = pq_signed_hash_types(version).is_some();
    roles
        .into_iter()
        .zip(script_pubkeys)
        .enumerate()
        .map(|(position, (role, script))| match role {
            Some(role) => Ok(role),
            None => match output::parse_output(&script.0) {
                Ok(None) => Ok(InputRole::NotPq),
                Ok(Some(_)) if !spendable => {
                    Err(PqAuthorizationError::PqSpendBeforeV5 { position })
                }
                Ok(Some(output)) => Ok(InputRole::Individual(output)),
                Err(error) => Err(PqAuthorizationError::UndefinedPqOutput { position, error }),
            },
        })
        .collect()
}

/// The transparent inputs of a transaction with the outputs they spend and the role the
/// PQ rules give each of them.
struct ClassifiedInputs<'a, TA: ::transparent::bundle::Authorization> {
    bundle: &'a Bundle<TA>,
    /// The values of the outputs that the inputs spend, in input order.
    amounts: Vec<Zatoshis>,
    /// The scripts of the outputs that the inputs spend, in input order.
    script_pubkeys: Vec<Script>,
    groups: Vec<TransparentInputGroup>,
    /// The role of each input, in input order.
    roles: Vec<InputRole>,
}

impl<'a, TA: TransparentAuthorizingContext> ClassifiedInputs<'a, TA> {
    /// Derives the groups of the transparent inputs of `tx` under the rules of
    /// [`transparent_input_groups`](super::v7::transparent_input_groups), and classifies
    /// the inputs with [`Self::new`]. Returns `None` for a transaction with no
    /// transparent bundle.
    fn of<A>(tx: &'a TransactionData<A>) -> Result<Option<Self>, PqAuthorizationError>
    where
        TA: ::transparent::bundle::Authorization<ScriptSig = Script>,
        A: Authorization<TransparentAuth = TA>,
    {
        let groups = transparent_input_groups_of(tx)?;
        tx.transparent_bundle()
            .map(|bundle| Self::new(tx.version(), bundle, groups))
            .transpose()
    }

    /// Reads the outputs that the inputs of `bundle` spend from its authorizing context,
    /// one for each input, and applies the rules of [`input_roles`]. `groups` are the
    /// groups of the inputs of `bundle`, in a transaction of `version`.
    fn new(
        version: TxVersion,
        bundle: &'a Bundle<TA>,
        groups: Vec<TransparentInputGroup>,
    ) -> Result<Self, PqAuthorizationError> {
        let amounts = bundle.authorization.input_amounts();
        let script_pubkeys = bundle.authorization.input_scriptpubkeys();
        let inputs = bundle.vin.len();
        if amounts.len() != inputs || script_pubkeys.len() != inputs {
            return Err(PqAuthorizationError::PreviousOutputCount {
                inputs,
                amounts: amounts.len(),
                script_pubkeys: script_pubkeys.len(),
            });
        }
        let roles = input_roles(version, &script_pubkeys, &groups)?;
        Ok(Self {
            bundle,
            amounts,
            script_pubkeys,
            groups,
            roles,
        })
    }

    /// The inputs whose `scriptSig` reveals a script, in input order: each input that
    /// spends a PQ output and signs individually, and the first input of each group.
    /// These are the inputs that a script runs for, once each.
    fn revealing_inputs(&self) -> impl Iterator<Item = RevealingInput<'_, TA>> {
        // The four lists have one entry for each input, which `Self::new` checked.
        self.bundle
            .vin
            .iter()
            .zip(&self.roles)
            .zip(self.amounts.iter().zip(&self.script_pubkeys))
            .enumerate()
            .filter_map(|(position, ((txin, role), (amount, script_pubkey)))| {
                let (output, group) = match *role {
                    InputRole::NotPq | InputRole::Covered { .. } => return None,
                    InputRole::Individual(output) => (output, None),
                    // `group` is the index that `input_roles` took from these groups.
                    InputRole::GroupFirst { output, group } => (output, Some(&self.groups[group])),
                };
                Some(RevealingInput {
                    position,
                    txin,
                    output,
                    amount: *amount,
                    script_pubkey,
                    group,
                })
            })
    }
}

/// A transparent input whose `scriptSig` reveals the script of the PQ output it spends.
struct RevealingInput<'a, TA: ::transparent::bundle::Authorization> {
    position: usize,
    txin: &'a TxIn<TA>,
    /// The output that the input spends.
    output: PqOutput,
    /// The value of that output.
    amount: Zatoshis,
    /// The script of that output.
    script_pubkey: &'a Script,
    /// The group that the input is the first input of, or `None` if it signs
    /// individually.
    group: Option<&'a TransparentInputGroup>,
}

impl<TA: ::transparent::bundle::Authorization> RevealingInput<'_, TA> {
    /// The message that the signatures in this input's `scriptSig` sign in a v7
    /// transaction: the group's message for the first input of a group, and the ZIP 248
    /// variant 0 digest of the input otherwise. `bundle` is the bundle of the input and
    /// `hashes` the prepared digests of its transaction.
    fn v7_message<A>(
        &self,
        bundle: &Bundle<TA>,
        hashes: &V7SignatureHashes<'_, A>,
    ) -> Result<[u8; 32], SighashError>
    where
        TA: TransparentAuthorizingContext,
        A: Authorization<TransparentAuth = TA>,
    {
        let digest = match self.group {
            Some(group) => {
                hashes.transparent_group_signature_hash(SighashType::ALL, group.positions())?
            }
            None => {
                let signable = TransparentSignableInput::from_parts(
                    bundle,
                    SighashType::ALL,
                    self.position,
                    // The v7 digest does not read the script code.
                    self.script_pubkey,
                    self.script_pubkey,
                    self.amount,
                )
                .map_err(|_| SighashError::IndexOutOfRange)?;
                hashes.signature_hash(&SignableInput::Transparent(signable))?
            }
        };
        Ok(*digest.as_ref())
    }

    /// The error for a run of this input's revealed script that did not authorize it,
    /// or the group it is the first input of.
    fn not_authorized(&self, failure: SpendFailure) -> PqAuthorizationError {
        match self.group {
            Some(_) => PqAuthorizationError::GroupSpend {
                first: self.position,
                failure,
            },
            None => PqAuthorizationError::IndividualSpend {
                position: self.position,
                failure,
            },
        }
    }
}

/// Runs the script that `txin` reveals for `output` once, under the PQ rules.
///
/// The lock-time check reads the transaction's `lock_time` and whether the sequence
/// number of `txin` is final. For a group, `txin` is the first input, whose sequence
/// number every input of the group has. The budget of signature checks is taken from
/// the size of the `scriptSig` of `txin`, as it is for any PQ spend.
fn run_revealed_script<TA>(
    output: &PqOutput,
    network: NetworkType,
    hash_types: SignedHashTypes,
    lock_time: u32,
    txin: &TxIn<TA>,
    sighash: SighashCalculator<'_>,
) -> Result<(), SpendFailure>
where
    TA: ::transparent::bundle::Authorization<ScriptSig = Script>,
{
    let checker = CallbackTransactionSignatureChecker {
        sighash,
        lock_time: i64::from(lock_time),
        is_final: txin.sequence() == u32::MAX,
    };
    match output.verify_spend(network, hash_types, &txin.script_sig().0.0, &checker) {
        Ok(true) => Ok(()),
        Ok(false) => Err(SpendFailure::EvaluatedFalse),
        Err(error) => Err(SpendFailure::Rejected(error)),
    }
}

/// Verifies the PQ authorization of every transparent input of `tx`, and reports how
/// each input is authorized, in input order.
///
/// The outputs that the inputs spend are read from the transparent authorizing context
/// of `tx`, one for each input in input order, as the signature digests read them. For
/// each input the report says one of:
///
/// - [`PqInputAuthorization::Individual`]: the input spends a PQ output, signs
///   individually, and the script it reveals ran once and returned true. In a v7
///   transaction every signature check used the ZIP 248 variant 0 digest of the input,
///   and each signature had to name `SIGHASH_ALL`. In a v5 or v6 transaction each used
///   the ZIP 244 digest of the input for the hash type the signature names.
/// - [`PqInputAuthorization::Group`]: the input spends a PQ output and is in a group.
///   The script that the group's first input reveals ran once, with every signature
///   check using the group's message and each signature naming `SIGHASH_ALL`, and
///   returned true. The lock-time check used the sequence number that all the inputs of
///   the group have, and the budget of signature checks came from the size of the first
///   input's `scriptSig` alone.
/// - [`PqInputAuthorization::NotPq`]: the input does not spend a PQ output. Nothing was
///   verified for it. The caller must verify it under its own script rules, with
///   `zcash_script`'s `Flags::PqOutputs` set.
///
/// Returns an error, and no report, unless every input that spends a PQ output is
/// authorized. Besides a failed run, these are errors:
///
/// - groups that break a rule of
///   [`transparent_input_groups`](super::v7::transparent_input_groups), which is
///   checked here again, whatever decoding checked;
/// - a context that does not describe one output for each input;
/// - a group whose inputs do not all spend outputs with one script, or whose script is
///   not a PQ output. So an input that does not spend a PQ output is never in a group;
/// - an input that spends an output in the PQ namespace that is not defined;
/// - an input that spends a PQ output in a transaction before v5.
///
/// An input is reported as [`PqInputAuthorization::Group`] only if the single run of
/// its group returned true in this call: the report is built after every run has
/// succeeded.
///
/// # Transaction versions
///
/// Only a v7 transaction has groups. In a v5 or v6 transaction every input signs
/// individually. A transaction before v5 cannot spend a PQ output, because its digest
/// commits only to the script code and not to the output being spent, and one that
/// spends none has every input reported as `NotPq`. A coinbase transaction before v7
/// has an input that spends no output: do not call this for one, since its context
/// cannot describe an output for that input.
///
/// # Cost
///
/// One script run for each group and for each input that spends a PQ output and signs
/// individually, and none for the other inputs. For a v7 transaction, the remaining work
/// is linear in the size of the transaction, up to the logarithmic factor of
/// [`transparent_input_groups`](super::v7::transparent_input_groups): the
/// transaction-wide digests are computed once, and each group's message once. No
/// digest is computed for a transaction in which no input spends a PQ output. For a v5
/// or v6 transaction each signature check computes the ZIP 244 digest, which is linear
/// in the number of inputs, as it is for any transparent input of those versions.
///
/// See the [module documentation](self) for why this is sound.
pub fn verify_pq_authorization<TA, SA, A>(
    tx: &TransactionData<A>,
    network: NetworkType,
) -> Result<Vec<PqInputAuthorization>, PqAuthorizationError>
where
    TA: TransparentAuthorizingContext<ScriptSig = Script>,
    SA: ::sapling::bundle::Authorization<
            SpendProof = GrothProofBytes,
            OutputProof = GrothProofBytes,
        >,
    A: Authorization<SaplingAuth = SA, TransparentAuth = TA>,
{
    let Some(classified) = ClassifiedInputs::of(tx)? else {
        return Ok(Vec::new());
    };
    match pq_signed_hash_types(tx.version()) {
        // `input_roles` returns an error for an input that spends a PQ output in a
        // transaction of such a version, so no input reveals a script and nothing runs.
        None => {}
        Some(SignedHashTypes::AllOnly) => run_v7_scripts(tx, network, &classified)?,
        Some(SignedHashTypes::Zip244) => run_zip_244_scripts(tx, network, &classified)?,
    }
    // Every run above returned true, or this point is not reached.
    Ok(classified
        .roles
        .iter()
        .enumerate()
        .map(|(position, role)| match *role {
            InputRole::NotPq => PqInputAuthorization::NotPq,
            InputRole::Individual(_) => PqInputAuthorization::Individual,
            InputRole::GroupFirst { .. } => PqInputAuthorization::Group { first: position },
            InputRole::Covered { first } => PqInputAuthorization::Group { first },
        })
        .collect())
}

/// Runs the revealed script of every group and of every individually signing PQ input
/// of a v7 transaction, in input order: each once, with every signature check using the
/// one message of that input or group, which is defined for `SIGHASH_ALL` only.
fn run_v7_scripts<TA, A>(
    tx: &TransactionData<A>,
    network: NetworkType,
    classified: &ClassifiedInputs<'_, TA>,
) -> Result<(), PqAuthorizationError>
where
    TA: TransparentAuthorizingContext<ScriptSig = Script>,
    A: Authorization<TransparentAuth = TA>,
{
    // The transaction-wide digests are computed for the first run and shared by the
    // rest, so a transaction in which no input spends a PQ output is not hashed.
    let mut prepared: Option<V7SignatureHashes<'_, A>> = None;
    for input in classified.revealing_inputs() {
        let no_message = |error| PqAuthorizationError::Digest {
            position: input.position,
            error,
        };
        let hashes = match &mut prepared {
            Some(hashes) => hashes,
            none => none.insert(V7SignatureHashes::new(tx).map_err(no_message)?),
        };
        let message = input
            .v7_message(classified.bundle, hashes)
            .map_err(no_message)?;
        // The evaluator refuses a hash type other than `SIGHASH_ALL` before it asks for
        // a message, and no message is given for one here either.
        let sighash = |_: &Code, hash_type: &HashType| {
            (hash_type.raw_bits() == i32::from(SIGHASH_ALL)).then(|| {
                count_digest_given();
                message
            })
        };
        run_revealed_script(
            &input.output,
            network,
            SignedHashTypes::AllOnly,
            tx.lock_time(),
            input.txin,
            &sighash,
        )
        .map_err(|failure| input.not_authorized(failure))?;
    }
    Ok(())
}

/// Runs the revealed script of every PQ input of a v5 or v6 transaction, in input
/// order. Every input signs individually, and each signature check uses the ZIP 244
/// digest of the input for the hash type that the signature names.
fn run_zip_244_scripts<TA, SA, A>(
    tx: &TransactionData<A>,
    network: NetworkType,
    classified: &ClassifiedInputs<'_, TA>,
) -> Result<(), PqAuthorizationError>
where
    TA: TransparentAuthorizingContext<ScriptSig = Script>,
    SA: ::sapling::bundle::Authorization<
            SpendProof = GrothProofBytes,
            OutputProof = GrothProofBytes,
        >,
    A: Authorization<SaplingAuth = SA, TransparentAuth = TA>,
{
    let bundle = classified.bundle;
    let mut txid_parts = None;
    for input in classified.revealing_inputs() {
        let txid_parts = &*txid_parts.get_or_insert_with(|| tx.digest(TxIdDigester));
        let sighash = |script_code: &Code, hash_type: &HashType| {
            let hash_type = u8::try_from(hash_type.raw_bits())
                .ok()
                .and_then(SighashType::parse)?;
            // ZIP 244 fails a `SIGHASH_SINGLE` signature on an input with no output at
            // its position. The digest function hashes no outputs for one instead, so
            // the rule is applied here.
            if hash_type.encode() & SIGHASH_MASK == SIGHASH_SINGLE
                && input.position >= bundle.vout.len()
            {
                return None;
            }
            let script_code = Script(script_code.clone());
            let signable = TransparentSignableInput::from_parts(
                bundle,
                hash_type,
                input.position,
                &script_code,
                input.script_pubkey,
                input.amount,
            )
            .ok()?;
            let digest =
                signature_hash(tx, &SignableInput::Transparent(signable), txid_parts).ok()?;
            count_digest_given();
            Some(*digest.as_ref())
        };
        run_revealed_script(
            &input.output,
            network,
            SignedHashTypes::Zip244,
            tx.lock_time(),
            input.txin,
            &sighash,
        )
        .map_err(|failure| input.not_authorized(failure))?;
    }
    Ok(())
}

/// Returns the signature-operation count that each transparent input of `tx`
/// contributes under the PQ rules, in input order.
///
/// - `None` for an input that does not spend a PQ output: the PQ rules count nothing
///   for it, and the caller's own count applies.
/// - For an input that spends a PQ output and signs individually, and for the first
///   input of a group, the count of the script it reveals:
///   [`PqSpend::sig_op_count`](output::PqSpend::sig_op_count), which is bounded by the
///   budget that the size of that input's `scriptSig` pays for. Use it in place of the
///   legacy count, which does not understand a PQ `scriptSig`.
/// - `Some(0)` for every other input of a group: it reveals no script and runs none.
///
/// So a group counts what a single input with the first input's `scriptSig` counts,
/// however many inputs it covers. No fee or limit is defined here: the counts are for
/// the caller's accounting.
///
/// No script runs. This applies the rules that need none, exactly as
/// [`verify_pq_authorization`] does and with the same errors, and checks that each
/// revealed script is the one its output commits to. An input whose `scriptSig` does not
/// reveal the committed script is an error, since it has no count.
///
/// The work is linear in the size of the transaction.
pub fn pq_sig_op_counts<TA, A>(
    tx: &TransactionData<A>,
) -> Result<Vec<Option<u32>>, PqAuthorizationError>
where
    TA: TransparentAuthorizingContext<ScriptSig = Script>,
    A: Authorization<TransparentAuth = TA>,
{
    let Some(classified) = ClassifiedInputs::of(tx)? else {
        return Ok(Vec::new());
    };
    let mut counts: Vec<Option<u32>> = classified
        .roles
        .iter()
        .map(|role| match role {
            InputRole::NotPq => None,
            // An input that reveals a script has its count set below.
            _ => Some(0),
        })
        .collect();
    for input in classified.revealing_inputs() {
        let spend = input
            .output
            .authenticate_spend(&input.txin.script_sig().0.0)
            .map_err(|error| input.not_authorized(SpendFailure::Rejected(error)))?;
        // There is one count for each input, and `position` is an input's.
        counts[input.position] = Some(spend.sig_op_count());
    }
    Ok(counts)
}
