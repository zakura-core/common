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
//! Grouping is permitted, not required. Inputs that could form one group may also sign
//! individually, or form several groups: a transaction may spend one script with two
//! groups, or with a group and an input that signs individually. Each group and each
//! such input is authorized on its own, by its own `scriptSig`.
//!
//! [`verify_pq_authorization`] is the one entry point for a verifier. It pairs each rule
//! with the digest the rule is for, so a caller cannot run a group under the digest of a
//! single input or the reverse. [`pq_sig_op_counts`] gives the signature-operation count
//! of each input under the same rules, and [`signing`] is the signer's side.
//!
//! The outputs that the inputs spend come from the transaction's transparent authorizing
//! context ([`TransparentAuthorizingContext`]), in input order. The caller answers for
//! the context describing the outputs that the inputs really spend. [One reading of the
//! spent outputs](#one-reading-of-the-spent-outputs) says how the scripts that the rules
//! compare are kept the same as the scripts that the signatures commit to.
//!
//! # For integrators
//!
//! The entry point needs a transparent authorization type that knows the spent outputs
//! and keeps each `scriptSig` as a script: `TransparentAuthorizingContext<ScriptSig =
//! Script>`. No type in this crate provides that. The authorized type has the
//! `scriptSig`s and not the spent outputs, and the types that know the spent outputs,
//! which are used while a transaction is built, do not keep each `scriptSig` as a
//! script. A node supplies its own type, which pairs a decoded transaction's inputs
//! with the outputs it looked up for them. It puts the data of a decoded transaction in
//! that form with [`TransactionData::map_authorization`], which replaces the
//! authorization types and keeps the v7 fields, so the signing modes of the inputs.
//! Each `scriptSig` goes through the mapping that the node supplies for it
//! ([`MapAuth::map_script_sig`](::transparent::bundle::MapAuth::map_script_sig)), so
//! the `scriptSig`s survive only if that mapping is the identity. A mapping that
//! changes or drops a `scriptSig` gives the verifier something other than what the
//! transaction carries.
//!
//! # Security argument
//!
//! ## What is claimed, and against whom
//!
//! The adversary chooses every byte of the transaction that is verified: its inputs,
//! outputs and other effects, the signing mode of each input, and each `scriptSig`.
//! They have seen every signature that the holders of the keys ever made, for any
//! transaction on any network. They do not hold the secret keys. SLH-DSA is assumed to
//! be existentially unforgeable under chosen-message attack: having seen signatures on
//! any messages they chose, they cannot make a signature that verifies for a message
//! its key holder did not sign. They cannot find collisions or second preimages for
//! SHA-256 or collisions for BLAKE2b-256. They do not choose what the verifier
//! supplies: the network, and the authorizing context, which describes the outputs
//! that the inputs really spend.
//!
//! The claim: if [`verify_pq_authorization`] returns a report for a v7 transaction,
//! then for every input that the report gives as
//! [`Individual`](PqInputAuthorization::Individual) or
//! [`Group`](PqInputAuthorization::Group), the script that the input's spent output
//! commits to ran to true once in that call, and every signature that the run accepted
//! was made by the holder of a key the script accepts, over a message that names this
//! transaction, the values and scripts of all the outputs it spends, and exactly the
//! inputs that the run authorizes: the one input, or every position of its group. The
//! signature was also made for this network and for the output's format and scheme.
//! Which keys the script accepts is the rule of its body, and
//! [no claim is made about it](#what-is-not-claimed).
//!
//! In a v5 or v6 transaction the same holds with the ZIP 244 digest as the message,
//! which names as much of the transaction as the hash type that the signer chose says.
//!
//! The claim rests on these:
//!
//! - **The script that accepts the key is the one the output commits to.** The output
//!   holds the SHA-256 hash of the script. The script that runs is the one revealed in
//!   the `scriptSig`, accepted only if it has that hash. So this rests on the
//!   second-preimage resistance of SHA-256 against a spender, and on its collision
//!   resistance against whoever chose the script. A body that embeds its keys accepts
//!   those keys only, since they are bytes of the committed script.
//! - **The signature is for the message.** This is the unforgeability of SLH-DSA
//!   assumed above.
//! - **Different authorizations have different messages.** This is the collision
//!   resistance of BLAKE2b-256, with the cases in
//!   [A signature cannot move](#a-signature-cannot-move).
//! - **The scripts compared are the scripts signed.** See
//!   [One reading of the spent outputs](#one-reading-of-the-spent-outputs).
//! - **A key signs only messages of this kind under this context.** Every signature is
//!   checked under an SLH-DSA context string that names the network, the output format
//!   and the scheme, so a signature made under any other context string does not verify
//!   here. It is assumed that the holder of a key signs, under this context string,
//!   only the digests defined here and in ZIP 244 and ZIP 248. If the holder also signs
//!   other 32-byte values under the same context string for another purpose, nothing
//!   here tells them apart. One key may be in several scripts: a signature by it is
//!   still for one transaction and one input or one list of positions.
//!
//! ## One reading of the spent outputs
//!
//! The rules compare the scripts of the spent outputs, and the signatures commit to
//! them. If the two could come from different answers of the authorizing context, a
//! group could be checked against one script and signed over another.
//!
//! For a v7 transaction they cannot. Each call reads the values and the scripts from
//! the context once. The rules run on those lists, and the same lists are handed to
//! the digest computation, which does not read the context again.
//!
//! For a v5 or v6 transaction the rules read the context once, and the ZIP 244 digest
//! reads it again for each signature check. Verification of these versions relies on
//! the context giving the same lists every time it is asked. An implementation of
//! [`TransparentAuthorizingContext`] must therefore answer from data that does not
//! change while a transaction is verified.
//!
//! ## Only a v7 transaction has groups
//!
//! Signing modes exist only in v7 data, so the groups derived from data of any other
//! version are empty. The step that gives each input its role does not rely on that:
//! it returns [`PqAuthorizationError::GroupOutsideV7`] for a group in a transaction of
//! another version. So the v5 and v6 path, which knows nothing of groups, never meets
//! an input that a group covers.
//!
//! ## Names
//!
//! `G` is a group with positions `p_0 < p_1 < ... < p_k`, and `m(G)` its message,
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
//! A signature verifies only for the message it was made for, under a key the committed
//! script accepts, in a context that names the network, format and scheme. So it is enough
//! that the messages differ, which holds unless BLAKE2b-256 collides:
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
//! [`verify_pq_authorization`] on every transaction that it validates with the PQ rules
//! in force, accept such a transaction only if it returns `Ok`, and run its own script
//! verification on exactly the inputs reported as `NotPq`, other than a coinbase input.
//! Among those transactions the call is safe for every one: one with no transparent
//! input has an empty report, and the input of a coinbase transaction before v7 is
//! reported as `NotPq` although it spends no output and has no script to verify.
//!
//! The entry point does not know the height. It treats every output in the PQ script
//! namespace as a PQ output, whatever rules were in force when the transaction is
//! validated. So a node must not call it, or must ignore its answer, for a transaction
//! that it validates under earlier rules, in which such a script is an ordinary one.
//!
//! Nor does it have a switch for groups. It accepts every valid group of a v7
//! transaction, so grouped authorization is in force wherever a node applies the PQ
//! rules through it. A node that must accept PQ spends and not groups for some
//! transaction, for example at heights before groups are in force, has to reject that
//! transaction itself when its report contains a
//! [`Group`](PqInputAuthorization::Group).
//!
//! A report is for the exact authorizing data it was computed from. The signing modes
//! and the `scriptSig`s are outside the transaction ID, so two transactions with one ID
//! can have different reports, and one can be authorized while the other is not. A
//! result must not be cached or reused by transaction ID alone.
//!
//! A covered input that is passed to
//! [`PqOutput::verify_spend`] by itself fails, because an empty `scriptSig` reveals no
//! script, and one passed to the legacy evaluator fails under `zcash_script`'s
//! `Flags::PqOutputs`, which refuses every script in the PQ namespace. In a v7
//! transaction the legacy evaluator must also run with `Flags::SigHashAllOnly`, since
//! every signature of a v7 transparent input names `SIGHASH_ALL`.
//!
//! ## What is not claimed
//!
//! - A node that does not opt in rejects these transactions at decoding. Whether groups
//!   are in force at a height is a rule of the node, not of this library.
//! - Groups across different scripts, such as two addresses of one wallet, are out of
//!   scope: nothing is shared between scripts, and each needs its own authorization.
//! - The committed script is the receiver's choice. A script that checks no signature
//!   authorizes its group as easily as it authorizes a single input.
//! - Which keys a script accepts is its body's own rule. A body need not embed its
//!   keys: it may take a key from the arguments of the `scriptSig`, which the spender
//!   chooses and the output does not commit to. Nothing here says that such a key
//!   belongs to anyone in particular, only that the committed script accepted it.
//! - [One run is the same as one run per input](#one-run-is-the-same-as-one-run-per-input)
//!   assumes that a PQ script can observe nothing about its own input except the
//!   message, the transaction's lock time and whether the input's sequence number is
//!   final. That holds for the operations a PQ script has today. An operation added
//!   later that reads something else of one input, such as a relative lock time or the
//!   value or age of the output being spent, would let the runs for two inputs of a
//!   group differ. One run would then no longer decide them all, unless the rule on
//!   groups is extended to require that value to be equal across the group as well.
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
    sighash_v7::SpentOutputs,
    v7::{TransparentGroupError, TransparentInputGroup, transparent_input_groups_of},
};

pub mod signing;

#[cfg(all(test, feature = "std"))]
std::thread_local! {
    /// The number of messages that the digest callbacks of this module have handed to
    /// signature checks on this thread. The evaluator asks for a message only for a
    /// signature it is about to verify, but this counts the messages, not the
    /// verifications.
    pub(super) static DIGESTS_GIVEN_TO_SIGNATURE_CHECKS: core::cell::Cell<usize> =
        const { core::cell::Cell::new(0) };
}

/// Records that a digest callback handed a message to a signature check.
#[cfg(all(test, feature = "std"))]
fn count_digest_given() {
    DIGESTS_GIVEN_TO_SIGNATURE_CHECKS.with(|count| count.set(count.get() + 1));
}

/// Records that a digest callback handed a message to a signature check. Only tests
/// count them.
#[cfg(not(all(test, feature = "std")))]
fn count_digest_given() {}

/// How the PQ rules authorize one transparent input, as [`verify_pq_authorization`]
/// reports it.
///
/// This enum is exhaustive on purpose, unlike the error types here. A node must handle
/// each answer explicitly, because each one says what the node still has to verify. A
/// catch-all arm in consensus code would hide a new answer, so a new answer should fail
/// to compile there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PqInputAuthorization {
    /// The input does not spend a PQ output, so the PQ rules say nothing about it and
    /// the caller's own script verification decides. It signs individually: an input
    /// that does not spend a PQ output is never in a group. The input of a coinbase
    /// transaction before v7, which spends no output, is reported this way too.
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
#[non_exhaustive]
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
/// Every variant names the input or the group at fault, except
/// [`PreviousOutputCount`](Self::PreviousOutputCount), which is about the description
/// of the spent outputs as a whole. The first failure found is
/// returned. The rules on the groups, on the description of the spent outputs and on
/// the outputs that the inputs and groups spend are checked for every group and input
/// first, before any script runs. Then the scripts run in input order. In a v7
/// transaction the message of each input or group is computed just before its run, so
/// a message that cannot be computed ([`Digest`](Self::Digest)) is found in input
/// order among the runs: after the failure of a run for an earlier input, and before
/// the run of a later one.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum PqAuthorizationError {
    /// The groups break a rule that the transaction decides by itself: see
    /// [`TransparentGroupError`].
    InputGroups(TransparentGroupError),
    /// The authorizing context does not describe one previous output for each
    /// transparent input. The input of a coinbase transaction before v7 spends no
    /// output, and needs none.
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
    /// The transaction is not a v7 transaction, and has a group whose first input is at
    /// `first`. Only a v7 transaction has signing modes, so this is data that no decoder
    /// or constructor of this crate produces.
    GroupOutsideV7 {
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
            Self::GroupOutsideV7 { first } => write!(
                f,
                "the group of transparent input {first} is in a transaction that is not v7"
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

/// Returns an error if a transaction of `version` has any of `groups`, unless it is a v7
/// transaction.
///
/// Only v7 data has signing modes, so the groups derived from other data are empty and
/// this never fails for a transaction that this crate decoded or constructed. It is
/// checked all the same: the scripts of v5 and v6 transactions are run input by input,
/// by code that knows nothing of groups, and an input that a group covers must never
/// reach it with a role.
fn groups_are_of_v7(
    version: TxVersion,
    groups: &[TransparentInputGroup],
) -> Result<(), PqAuthorizationError> {
    match (version, groups.first()) {
        (TxVersion::V7, _) | (_, None) => Ok(()),
        (_, Some(group)) => Err(PqAuthorizationError::GroupOutsideV7 {
            first: group.first(),
        }),
    }
}

/// Whether the single transparent input of `bundle` is the input of a coinbase
/// transaction of `version`, which spends no output.
///
/// Before v7 a coinbase transaction has one transparent input, whose previous output is
/// null. A v7 coinbase transaction has a coinbase bundle in its place and no transparent
/// input, so a v7 input is never of this kind: an input of a v7 transaction with a null
/// previous output is treated as any other input.
fn is_coinbase_input<TA: ::transparent::bundle::Authorization>(
    version: TxVersion,
    bundle: &Bundle<TA>,
) -> bool {
    version != TxVersion::V7 && bundle.is_coinbase()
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
/// every position in a group has a script. The caller has checked that only a v7
/// transaction has groups ([`groups_are_of_v7`]). Returns an error unless:
///
/// - the output that a group's first input spends has a script that is a PQ output of a
///   defined format and scheme;
/// - every input that the group covers spends an output whose script equals that
///   script, byte for byte;
/// - no input spends an output in the PQ namespace that is not defined;
/// - `version` is v5 or later, if any input spends a PQ output.
///
/// The first two are checked in that order for each group, so a group that breaks both
/// is reported for the script of its first input.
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
        // The first script is read before any script is compared with it, so a group
        // over scripts that are not PQ outputs is refused without comparing them.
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
        for position in input_group.positions().iter().copied() {
            if position == first {
                continue;
            }
            if script_pubkeys[position] != *first_script {
                return Err(PqAuthorizationError::GroupScriptMismatch { position, first });
            }
            roles[position] = Some(InputRole::Covered { first });
        }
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
    /// The values and scripts of the outputs that the inputs spend, in input order, as
    /// the authorizing context gave them when it was read, once. The roles were decided
    /// from these scripts, and the v7 digests are computed from this same description.
    /// It is empty for the input of a coinbase transaction before v7.
    spent: SpentOutputs,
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
    /// once and one for each input, and applies the rules of [`input_roles`]. `groups`
    /// are the groups of the inputs of `bundle`, in a transaction of `version`.
    ///
    /// The input of a coinbase transaction before v7 spends no output. The context is
    /// not read for it, and its role is [`InputRole::NotPq`].
    fn new(
        version: TxVersion,
        bundle: &'a Bundle<TA>,
        groups: Vec<TransparentInputGroup>,
    ) -> Result<Self, PqAuthorizationError> {
        groups_are_of_v7(version, &groups)?;
        if is_coinbase_input(version, bundle) {
            return Ok(Self {
                bundle,
                spent: SpentOutputs::default(),
                groups,
                roles: alloc::vec![InputRole::NotPq],
            });
        }
        let spent = SpentOutputs::read(bundle);
        let inputs = bundle.vin.len();
        if !spent.describes(inputs) {
            return Err(PqAuthorizationError::PreviousOutputCount {
                inputs,
                amounts: spent.amounts().len(),
                script_pubkeys: spent.script_pubkeys().len(),
            });
        }
        let roles = input_roles(version, spent.script_pubkeys(), &groups)?;
        Ok(Self {
            bundle,
            spent,
            groups,
            roles,
        })
    }

    /// The inputs whose `scriptSig` reveals a script, in input order: each input that
    /// spends a PQ output and signs individually, and the first input of each group.
    /// These are the inputs that a script runs for, once each.
    fn revealing_inputs(&self) -> impl Iterator<Item = RevealingInput<'_, TA>> {
        let inputs = &self.bundle.vin;
        // A missing role would leave an input without a run, so the roles are counted
        // and not zipped with the inputs.
        assert_eq!(
            self.roles.len(),
            inputs.len(),
            "`Self::new` gives each input one role"
        );
        let (amounts, script_pubkeys) = (self.spent.amounts(), self.spent.script_pubkeys());
        self.roles
            .iter()
            .enumerate()
            .filter_map(move |(position, role)| {
                let (output, group) = match *role {
                    InputRole::NotPq | InputRole::Covered { .. } => return None,
                    InputRole::Individual(output) => (output, None),
                    // `group` is the index that `input_roles` took from these groups.
                    InputRole::GroupFirst { output, group } => (output, Some(&self.groups[group])),
                };
                // `Self::new` gives an input one of these two roles only when it has
                // read one spent output for each input. The lists are indexed, not
                // zipped: if one were shorter, this would stop with a panic, and never
                // pass over an input whose script must run.
                Some(RevealingInput {
                    position,
                    txin: &inputs[position],
                    output,
                    amount: amounts[position],
                    script_pubkey: &script_pubkeys[position],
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
///   verified for it. Unless it is the input of a coinbase transaction, which spends
///   no output, the caller must verify it under its own script rules, with
///   `zcash_script`'s `Flags::PqOutputs` set, so that no script in the PQ namespace is
///   run as a legacy script. In a v7 transaction the caller must also set
///   `Flags::SigHashAllOnly`, since ZIP 248 lets a v7 signature name `SIGHASH_ALL`
///   only: `Flags::PqOutputs` alone does not enforce that for a legacy input.
///
/// Returns an error, and no report, unless every input that spends a PQ output is
/// authorized. Besides a failed run, these are errors:
///
/// - groups that break a rule of
///   [`transparent_input_groups`](super::v7::transparent_input_groups), which is
///   checked here again, whatever decoding checked;
/// - a context that does not describe one output for each input, except for the input
///   of a coinbase transaction before v7;
/// - a group whose inputs do not all spend outputs with one script, or whose script is
///   not a PQ output. So an input that does not spend a PQ output is never in a group;
/// - an input that spends an output in the PQ namespace that is not defined;
/// - an input that spends a PQ output in a transaction before v5;
/// - a v7 input or group whose message cannot be computed
///   ([`PqAuthorizationError::Digest`]). The message is computed before the run,
///   whether or not the script goes on to check a signature. So an input that signs
///   individually at position 65,536 or higher is an error even if its script checks no
///   signature: the position does not fit the two bytes that the message has for it.
///   No transaction within the block size limit has that many inputs.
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
/// spends none has every input reported as `NotPq`.
///
/// # Which transactions to call this for
///
/// Call this for every transaction that the node validates with the PQ rules in force,
/// and for no other. Every output in the PQ script namespace is treated as a PQ output
/// here, whatever the height, so a node must not call this, or must ignore its answer,
/// for a transaction that it validates under earlier rules.
///
/// A valid group of a v7 transaction is always accepted: this function has no switch
/// that turns groups off. Grouped authorization is therefore in force wherever the PQ
/// rules are applied through it. A node that must accept PQ spends and not groups for
/// some transaction has to reject any transaction whose report contains a
/// [`PqInputAuthorization::Group`].
///
/// The answer is for this exact authorizing data. Signing modes and `scriptSig`s are
/// outside the transaction ID, so a result must not be cached or reused by transaction
/// ID alone.
///
/// # Coinbase transactions
///
/// A coinbase transaction needs no special handling by the caller. One before v7 has one
/// transparent input, with a null previous output, which spends no output. It is
/// reported as `NotPq`, no script runs, and the context is not asked to describe an
/// output for it. A v7 coinbase transaction has a coinbase bundle in place of that
/// input and no transparent input, so its report is empty.
///
/// # The authorizing context
///
/// `TA` must know the spent outputs and keep each `scriptSig` as a script. No type in
/// this crate does both, so a node supplies its own: see the
/// [module documentation](self#for-integrators).
///
/// # Cost
///
/// One script run for each group and for each input that spends a PQ output and signs
/// individually, and none for the other inputs. For a v7 transaction, the remaining work
/// is linear in the size of the transaction, up to the logarithmic factor of
/// [`transparent_input_groups`](super::v7::transparent_input_groups): the
/// transaction-wide digests are computed once, and each group's message once. No
/// digest is computed for a transaction in which no input spends a PQ output. For a v5
/// or v6 transaction each signature check computes the ZIP 244 digest. That reads the
/// authorizing context again and is linear in the number of inputs, as it is for any
/// transparent input of those versions.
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
        // Nothing runs for a version before v5. Classification returns an error for an
        // input that spends a PQ output in a transaction of such a version, and for
        // any group, so no input has a role that needs a run. That is checked here and
        // not trusted: the report below is built from the roles alone.
        None => roles_need_no_run(&classified.roles)?,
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

/// Returns an error unless every one of `roles`, the roles of the inputs of a
/// transaction in input order, is [`InputRole::NotPq`]: the only role that an input is
/// reported for without a script run.
///
/// The error is the one that classification returns for such an input: for an input
/// that spends a PQ output and signs individually,
/// [`PqAuthorizationError::PqSpendBeforeV5`], and for an input in a group,
/// [`PqAuthorizationError::GroupOutsideV7`].
fn roles_need_no_run(roles: &[InputRole]) -> Result<(), PqAuthorizationError> {
    roles
        .iter()
        .enumerate()
        .try_for_each(|(position, role)| match *role {
            InputRole::NotPq => Ok(()),
            InputRole::Individual(_) => Err(PqAuthorizationError::PqSpendBeforeV5 { position }),
            InputRole::GroupFirst { .. } => {
                Err(PqAuthorizationError::GroupOutsideV7 { first: position })
            }
            InputRole::Covered { first } => Err(PqAuthorizationError::GroupOutsideV7 { first }),
        })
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
    // rest, so a transaction in which no input spends a PQ output is not hashed. They
    // are computed from the description of the spent outputs that the roles were
    // decided from, not from another reading of the context.
    let mut prepared: Option<V7SignatureHashes<'_, A>> = None;
    for input in classified.revealing_inputs() {
        let no_message = |error| PqAuthorizationError::Digest {
            position: input.position,
            error,
        };
        let hashes = match &mut prepared {
            Some(hashes) => hashes,
            none => none.insert(
                V7SignatureHashes::with_spent_outputs(tx, &classified.spent).map_err(no_message)?,
            ),
        };
        // The message is computed here, before the run, whether or not the script goes
        // on to check a signature. The v5 and v6 path computes its digest only when a
        // signature check asks for one. The difference changes no verdict that depends
        // on a signature: the only error this computation can add is for a position
        // that does not fit in the two bytes of the message, above 65,535, and such a
        // transaction is rejected here rather than run.
        let message = input
            .v7_message(classified.bundle, hashes)
            .map_err(no_message)?;
        let sighash = |_: &Code, hash_type: &HashType| {
            let message = v7_message_for(hash_type, message)?;
            count_digest_given();
            Some(message)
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

/// Returns `message`, the one message of a v7 input or group, to a signature check
/// whose signature names `hash_type`, or `None` unless that is `SIGHASH_ALL`, the only
/// hash type the message is defined for.
///
/// This is a second line of defence. Under [`SignedHashTypes::AllOnly`] the evaluator
/// refuses any other hash type before it asks for a message, so a run never reaches the
/// refusal here. It is kept so that the message is never handed out for another hash
/// type, whatever the evaluator does.
fn v7_message_for(hash_type: &HashType, message: [u8; 32]) -> Option<[u8; 32]> {
    (hash_type.raw_bits() == i32::from(SIGHASH_ALL)).then_some(message)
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
///   for it, and the caller's own count applies. The input of a coinbase transaction
///   before v7, which spends no output, has `None` too.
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
/// No script runs and no message is computed. This shares two things with
/// [`verify_pq_authorization`], and returns the same error for each: the rules that
/// need no script run (on the groups, on the description of the spent outputs, and on
/// the outputs that the inputs and groups spend), and the check that each revealed
/// script is the one its output commits to. An input whose `scriptSig` does not reveal
/// the committed script is an error, since it has no count.
///
/// The counts are not a verdict. This can return counts for a transaction that
/// verification rejects: one in which a script fails, or one with a message that
/// cannot be computed. When a transaction breaks more than one rule the two functions
/// may name different ones, because verification runs each script in input order, and
/// stops at the first that fails, where this only reads what each `scriptSig` reveals.
///
/// The work is linear in the size of the transaction, up to the logarithmic factor of
/// [`transparent_input_groups`](super::v7::transparent_input_groups), which derives the
/// groups here as it does for verification.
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

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;

    use ::transparent::{
        address::Script,
        bundle::{Authorization, Bundle, OutPoint, TxIn},
        pq::{
            ParameterSet,
            output::{self, PqOutput},
        },
        sighash::TransparentAuthorizingContext,
    };
    use zcash_protocol::value::Zatoshis;

    use zcash_script::{script::Code, signature::HashType};

    use super::{
        ClassifiedInputs, InputRole, PqAuthorizationError, roles_need_no_run, v7_message_for,
    };
    use crate::transaction::{
        TxVersion,
        sighash_v7::SpentOutputs,
        v7::{
            GroupingInput, TransparentInputGroup, TransparentSigningMode, transparent_input_groups,
        },
    };

    const INPUTS: u32 = 3;

    /// A context whose inputs each spend 100 zatoshis from an output with an empty
    /// script, which is not a PQ output.
    #[derive(Debug)]
    struct EmptyScripts;

    impl Authorization for EmptyScripts {
        type ScriptSig = Script;
    }

    impl TransparentAuthorizingContext for EmptyScripts {
        fn input_amounts(&self) -> Vec<Zatoshis> {
            (0..INPUTS).map(|_| Zatoshis::const_from_u64(100)).collect()
        }

        fn input_scriptpubkeys(&self) -> Vec<Script> {
            (0..INPUTS).map(|_| Script::default()).collect()
        }
    }

    /// One group of the first two of the three inputs.
    fn one_group() -> Vec<TransparentInputGroup> {
        let input = |signing_mode, script_sig_is_empty| GroupingInput {
            signing_mode,
            sequence: 0,
            script_sig_is_empty,
        };
        let grouped = TransparentSigningMode::Group { first: 0 };
        transparent_input_groups(&[
            input(grouped, false),
            input(grouped, true),
            input(TransparentSigningMode::Individual, true),
        ])
        .expect("two inputs with one sequence number, the first with a scriptSig")
    }

    /// The public functions cannot reach this: only v7 data has signing modes, so they
    /// derive no group for a transaction of another version.
    #[test]
    fn a_group_in_a_transaction_that_is_not_v7_is_an_error() {
        let bundle = bundle();
        let classify = |version, groups| ClassifiedInputs::new(version, &bundle, groups).map(drop);
        for version in [
            TxVersion::Sprout(1),
            TxVersion::Sprout(2),
            TxVersion::V3,
            TxVersion::V4,
            TxVersion::V5,
            TxVersion::V6,
        ] {
            assert_eq!(
                classify(version, one_group()),
                Err(PqAuthorizationError::GroupOutsideV7 { first: 0 }),
                "{version:?}"
            );
            // Without a group there is nothing to refuse.
            assert_eq!(classify(version, Vec::new()), Ok(()), "{version:?}");
        }
        // In a v7 transaction the group is classified, and fails for the outputs it
        // spends, which are not PQ outputs.
        assert_eq!(
            classify(TxVersion::V7, one_group()),
            Err(PqAuthorizationError::GroupNotPqOutput { first: 0 })
        );
    }

    /// A bundle of [`INPUTS`] inputs with no `scriptSig`.
    fn bundle() -> Bundle<EmptyScripts> {
        Bundle {
            vin: (0..INPUTS)
                .map(|index| TxIn::from_parts(OutPoint::new([7; 32], index), Script::default(), 0))
                .collect(),
            vout: Vec::new(),
            authorization: EmptyScripts,
        }
    }

    /// A PQ output, which commits to the script `OP_1`.
    fn pq_output() -> PqOutput {
        let script = output::output_script(ParameterSet::Sha2_128f, &Code(alloc::vec![0x51]))
            .expect("a body of one byte is within the size limit");
        output::parse_output(&script)
            .expect("the script was built as a defined PQ output")
            .expect("the script is in the PQ namespace")
    }

    /// The public functions cannot reach this: classification gives no role that needs
    /// a run to an input of a transaction before v5, so the check is called directly.
    #[test]
    fn a_role_that_needs_a_run_is_refused_where_no_script_runs() {
        let output = pq_output();
        assert_eq!(roles_need_no_run(&[InputRole::NotPq; 3]), Ok(()));
        assert_eq!(roles_need_no_run(&[]), Ok(()));
        assert_eq!(
            roles_need_no_run(&[InputRole::NotPq, InputRole::Individual(output)]),
            Err(PqAuthorizationError::PqSpendBeforeV5 { position: 1 })
        );
        assert_eq!(
            roles_need_no_run(&[InputRole::NotPq, InputRole::GroupFirst { output, group: 0 }]),
            Err(PqAuthorizationError::GroupOutsideV7 { first: 1 })
        );
        assert_eq!(
            roles_need_no_run(&[InputRole::NotPq, InputRole::Covered { first: 0 }]),
            Err(PqAuthorizationError::GroupOutsideV7 { first: 0 })
        );
    }

    /// `ClassifiedInputs::new` never builds this, so it is built by hand: an input that
    /// reveals a script, and no description of the output it spends.
    #[test]
    #[should_panic(expected = "index out of bounds")]
    fn an_input_that_reveals_a_script_is_not_passed_over_for_lack_of_a_spent_output() {
        let bundle = bundle();
        let classified = ClassifiedInputs {
            bundle: &bundle,
            spent: SpentOutputs::default(),
            groups: Vec::new(),
            roles: alloc::vec![
                InputRole::NotPq,
                InputRole::NotPq,
                InputRole::Individual(pq_output()),
            ],
        };
        let _ = classified.revealing_inputs().count();
    }

    /// `ClassifiedInputs::new` never builds this either: fewer roles than inputs.
    #[test]
    #[should_panic(expected = "gives each input one role")]
    fn an_input_without_a_role_is_not_passed_over() {
        let bundle = bundle();
        let classified = ClassifiedInputs {
            bundle: &bundle,
            spent: SpentOutputs::read(&bundle),
            groups: Vec::new(),
            roles: alloc::vec![InputRole::NotPq; 2],
        };
        let _ = classified.revealing_inputs().count();
    }

    /// No run reaches the refusal, since the evaluator refuses the hash type first, so
    /// it is called here directly.
    #[test]
    fn the_v7_message_is_given_to_a_sighash_all_signature_only() {
        let message = [9; 32];
        let named = |bits| HashType::from_bits(bits, false).expect("not a strict reading");
        assert_eq!(v7_message_for(&named(0x01), message), Some(message));
        // The other hash types of ZIP 244, and bits that only a reading that is not
        // strict accepts.
        for bits in [0x02, 0x03, 0x81, 0x82, 0x83, 0x00, 0x41, 0x101] {
            assert_eq!(v7_message_for(&named(bits), message), None, "{bits:#x}");
        }
    }
}
