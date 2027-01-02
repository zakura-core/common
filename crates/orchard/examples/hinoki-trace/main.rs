//! Generate synthetic, private serial host captures. Never publish the output directory.
use orchard::{
    circuit::ironwood_joinsplit::BonsaiAuthorization,
    hardware_wallet::{BONSAI_V2, DeviceSecrets},
    keys::SpendingKey,
};
use rand_chacha::ChaCha12Rng;
use serde_json::json;
use std::{env, fs, ops::Range, path::PathBuf};
use zpq_blake2_144::{KeyMode, SigningKey};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    if cfg!(feature = "multicore") || hinoki::trace::MULTICORE {
        return Err("hinoki-trace needs a serial build: use -p zakura-orchard --no-default-features --features hinoki-trace".into());
    }
    let mut args = env::args().skip(1);
    let command = args.next().ok_or("expected keygen, prove or bundle")?;
    let prove = match command.as_str() {
        "keygen" => false,
        "prove" | "bundle" => true,
        _ => return Err("unknown command".into()),
    };
    let (mut circuit, mut out, mut case, mut tape, mut compare) = (None, None, 1usize, 1u64, false);
    while let Some(flag) = args.next() {
        if flag == "--compare-sink" {
            compare = true;
            continue;
        }
        let value = args.next().ok_or("missing flag value")?;
        match flag.as_str() {
            "--circuit" => circuit = Some(value),
            "--out" => out = Some(PathBuf::from(value)),
            "--case" => {
                case = value
                    .strip_prefix("synthetic-")
                    .ok_or("expected synthetic-N")?
                    .parse()?
            }
            "--tape" => tape = value.parse()?,
            _ => return Err(format!("unknown option {flag}").into()),
        }
    }
    if compare && !prove {
        return Err("--compare-sink requires prove or bundle".into());
    }
    let circuit = circuit.ok_or("missing --circuit")?;
    let recipe: fn(usize, bool) -> Result<Vec<u8>, String> = match circuit.as_str() {
        "payment2-sk" => |case, prove| orchard::trace_payment::<ChaCha12Rng, 2>(case, prove, None),
        "payment2-bonsai" => |case, prove| orchard::trace_payment::<ChaCha12Rng, 2>(case, prove, Some(sign_bonsai_payment)),
        "payment5-sk" => |case, prove| orchard::trace_payment::<ChaCha12Rng, 5>(case, prove, None),
        "payment5-bonsai" => |case, prove| orchard::trace_payment::<ChaCha12Rng, 5>(case, prove, Some(sign_bonsai_payment)),
        "ks-auth" => |case, prove| orchard::trace_ks(case, prove).map_err(str::to_owned),
        "ks-validity" => orchard::trace_ks_validity::<ChaCha12Rng>,
        "ks-orchard" => orchard::trace_ks_orchard::<ChaCha12Rng>,
        "js2" => |case, prove| orchard::trace_js::<ChaCha12Rng>(case, prove).map_err(str::to_owned),
        _ => return Err("expected payment2-sk, payment2-bonsai, payment5-sk, payment5-bonsai, ks-auth, ks-validity, ks-orchard or js2".into()),
    };
    let out = out.ok_or("missing --out")?;
    if out.exists() {
        return Err("output already exists".into());
    }
    let (result, mut files) = hinoki::trace::capture(tape, true, || recipe(case, prove));
    let bytes = result?;
    if compare && bytes != hinoki::trace::capture(tape, false, || recipe(case, prove)).0? {
        return Err("sink changed proof".into());
    }
    if prove {
        files.insert("run/result".into(), bytes);
        files.insert("run/status".into(), vec![1]);
        files.insert("run/tape".into(), tape.to_le_bytes().to_vec());
        files.insert("run/key".into(), files["key/digest"].clone());
    }
    let (words, []) = files["key/policy"].as_chunks::<8>() else {
        return Err("truncated policy word".into());
    };
    let policy: Vec<_> = words.iter().copied().map(u64::from_le_bytes).collect();
    let mut manifest = json!({
        "schema": 2, "advice_layout": "witness-reads-v1",
        "debug_assertions": hinoki::trace::DEBUG_ASSERTIONS,
        "adapter": env!("ADAPTER"), "toolchain": env!("RUSTC_ID"),
        "features": ["hinoki-trace", "serial"], "circuit": circuit,
        "domain": std::str::from_utf8(&files["key/domain"])?,
        "frame": files["key/frame"], "policy": policy, "oracle": "concrete",
        "case": case, "tape": tape, "sink_compared": compare,
        "command": command, "files": {}
    });
    if let Some(parent) = out.parent() {
        fs::create_dir_all(parent)?;
    }
    let mut dir = fs::DirBuilder::new();
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut dir, 0o700);
    dir.create(&out)?;
    for (name, data) in files {
        let path = out.join(&name);
        fs::create_dir_all(path.parent().unwrap())?;
        fs::write(path, &data)?;
        manifest["files"][name] =
            json!({"bytes":data.len(),"blake2s":blake2s_simd::blake2s(&data).to_hex().as_str()});
    }
    fs::write(
        out.join("manifest.json"),
        serde_json::to_vec_pretty(&manifest)?,
    )?;
    println!(
        "{circuit} policy {} frame {} verified={prove}",
        manifest["policy"], manifest["frame"]
    );
    Ok(())
}

/// Produce a Bonsai authorization for a synthetic Payment using the example's signer.
fn sign_bonsai_payment(
    sk: &SpendingKey,
    message: &[u8],
    inputs: Range<u16>,
) -> Result<BonsaiAuthorization, &'static str> {
    let mut secrets = DeviceSecrets::derive(sk);
    let signing_key = SigningKey::from_seed(
        KeyMode::Regular,
        &mut secrets.bonsai_secret,
        secrets.bonsai_public_seed,
    );
    Ok(BonsaiAuthorization {
        public_key: signing_key.public_key(),
        signature: signing_key
            .sign(message, BONSAI_V2.context)
            .map_err(|_| "synthetic Bonsai signing failed")?,
        inputs,
    })
}
