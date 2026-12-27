//! Legacy and PQ transparent fields share a bundle and a lock time.
use super::{PqInput, PqOutput, V7Fields, amount, required, sighash};
use crate::{DecodeError, Reader, TransactionView, TransparentInput, TransparentOutput};

// Common uses a 16-bit index for each input within its own bundle.
const MAX_V7_INPUT_COUNT: usize = 65_536;

fn input_count(reader: &mut Reader<'_>, field: &'static str) -> Result<usize, DecodeError> {
    let count = reader.compact_size(field)?;
    if count > MAX_V7_INPUT_COUNT {
        return Err(DecodeError::InvalidV7("too many transparent inputs"));
    }
    reader.check_count(field, count, 40)?;
    Ok(count)
}

pub(super) fn read<'a>(
    view: &mut TransactionView<'a>,
    fields: &mut V7Fields<'a>,
    e: &mut Reader<'a>,
    auth: &mut Option<Reader<'a>>,
) -> Result<(), DecodeError> {
    let n = input_count(e, "legacy inputs")?;
    view.transparent_inputs = e.elements(n, |r| {
        let input = TransparentInput {
            prevout_txid: r.array("prevout txid")?,
            prevout_index: r.u32_le("prevout index")?,
            sequence: r.u32_le("sequence")?,
            script_sig: &[],
        };
        if input.prevout_txid == &[0; 32] && input.prevout_index == u32::MAX {
            return Err(DecodeError::InvalidV7("null legacy prevout"));
        }
        Ok(input)
    })?;
    let legacy_outputs = e.count("legacy outputs", 9)?;
    view.transparent_outputs = e.elements(legacy_outputs, |r| {
        Ok(TransparentOutput {
            value: amount(r)?,
            script_pubkey: r.var_bytes("scriptPubKey")?,
        })
    })?;
    let start = e.position();
    let pq_ins = input_count(e, "PQ inputs")?;
    fields.pq_inputs = e.elements(pq_ins, |r| {
        let input = PqInput {
            prevout_txid: r.array("PQ prevout txid")?,
            prevout_index: r.u32_le("PQ prevout index")?,
            sequence: r.u32_le("PQ sequence")?,
            script_sig: &[],
        };
        if input.prevout_txid == &[0; 32] && input.prevout_index == u32::MAX {
            return Err(DecodeError::InvalidV7("null PQ prevout"));
        }
        Ok(input)
    })?;
    let pq_outs = e.count("PQ outputs", 42)?;
    fields.pq_outputs.reserve(pq_outs);
    for offset in 0..pq_outs {
        let r = &mut *e;
        let value = amount(r)?;
        let format = r.u8("PQ format")?;
        let scheme = r.u8("PQ scheme")?;
        if (format, scheme) != (0, 1) {
            return Err(DecodeError::InvalidV7(
                "unassigned PQ output format or scheme",
            ));
        }
        // Two CompactSize counts sum to at most 2 * MAX_COMPACT_SIZE.
        let outpoint_index = (legacy_outputs + offset) as u32;
        fields.pq_outputs.push(PqOutput {
            outpoint_index,
            value,
            format,
            scheme,
            commitment: r.array("PQ commitment")?,
        });
    }
    fields.pq_effects = e.since(start);
    if n == 0 && pq_ins == 0 {
        if legacy_outputs == 0 && pq_outs == 0 {
            return Err(DecodeError::InvalidV7("empty transparent bundle"));
        }
        if auth.is_some() {
            return Err(DecodeError::InvalidV7(
                "transparent authorization without inputs",
            ));
        }
    } else {
        view.lock_time = e.u32_le("lock time")?;
        let a = required(auth)?;
        for script in view
            .transparent_inputs
            .iter_mut()
            .map(|i| &mut i.script_sig)
            .chain(fields.pq_inputs.iter_mut().map(|i| &mut i.script_sig))
        {
            sighash(a)?;
            *script = a.var_bytes("input script")?;
        }
    }
    Ok(())
}

#[test]
fn input_counts_match_common_at_the_index_limit() {
    for count in [65_536u32, 65_537] {
        let mut bytes = alloc::vec![0xfe];
        bytes.extend(count.to_le_bytes());
        if count == 65_536 {
            bytes.resize(bytes.len() + 40 * count as usize, 0);
        }
        let result = input_count(&mut Reader::new(&bytes), "inputs");
        if count == 65_536 {
            assert_eq!(result, Ok(65_536));
        } else {
            assert_eq!(
                result,
                Err(DecodeError::InvalidV7("too many transparent inputs"))
            );
        }
    }
}
