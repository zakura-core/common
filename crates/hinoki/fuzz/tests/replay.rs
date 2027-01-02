//! Non-libFuzzer smoke and regression replay test for the Hinoki verifier fuzz targets.

use ff::Field;
use pasta_curves::pallas::Base as Fp;
use zakura_hinoki_fuzz::{fixtures, fuzz_decode_and_verify, fuzz_mutated_valid_proof};

#[test]
fn replay_edge_cases_and_mutations() {
    let all = fixtures();

    // Empty, tiny, and max-u32 stream-length inputs across all fixtures.
    let mut max_len_prefix = vec![0u8; 108];
    max_len_prefix[104..108].copy_from_slice(&u32::MAX.to_le_bytes());

    for fixture_byte in 0u8..3u8 {
        let idx = fixture_byte as usize;
        let fixture = &all[idx];

        // Confirm valid proof reaches verification and succeeds on its own key & instance.
        let decoded = fixture
            .verifier
            .decode_proof(&fixture.valid_proof)
            .expect("valid proof must decode");
        assert!(
            fixture.verifier.verify(&fixture.instance_refs(), &decoded),
            "valid proof must verify for {}",
            fixture.name
        );

        // Genuinely different public inputs must be rejected.
        if let Some(first_col) = fixture.instance.first() {
            let mut wrong_col = first_col.clone();
            wrong_col[0] += Fp::ONE;
            assert!(
                !fixture.verifier.verify(&[wrong_col.as_slice()], &decoded),
                "wrong public input accepted for {}",
                fixture.name
            );
        }

        // Cross-key verification must reject (either decode failure or verify == false).
        for (other_idx, other) in all.iter().enumerate() {
            if other_idx == idx {
                continue;
            }
            if let Some(other_proof) = other.verifier.decode_proof(&fixture.valid_proof) {
                assert!(
                    !other.verifier.verify(&other.instance_refs(), &other_proof),
                    "proof for {} accepted by key {}",
                    fixture.name,
                    other.name
                );
            }
        }

        fuzz_decode_and_verify(&[fixture_byte]);
        fuzz_decode_and_verify(&[fixture_byte, 0, 1, 2, 3]);
        let mut payload = vec![fixture_byte];
        payload.extend_from_slice(&max_len_prefix);
        fuzz_decode_and_verify(&payload);

        // Valid proof with valid and mutated instance modes.
        for inst_mode in 0u8..5u8 {
            let mut valid = vec![fixture_byte | (inst_mode << 2)];
            valid.extend_from_slice(&all[fixture_byte as usize].valid_proof);
            fuzz_decode_and_verify(&valid);
        }

        // Targeted single-bit flips across the entire valid proof.
        for pos in (0..64u8).map(|k| k) {
            fuzz_mutated_valid_proof(&[fixture_byte, 5, pos % 4, pos]);
        }
        // Unmodified valid proof must decode and verify cleanly.
        fuzz_mutated_valid_proof(&[fixture_byte]);
        // Stream header corruption, truncation, extension.
        fuzz_mutated_valid_proof(&[fixture_byte, 4, 0, 0, 0, 0]);
        fuzz_mutated_valid_proof(&[fixture_byte, 2, 1]);
        fuzz_mutated_valid_proof(&[fixture_byte, 3, 2, 0xaa, 0xbb]);
    }

    // Checked-in valid decode seeds must stay in sync with the pinned proofs
    // and decode/verify cleanly.
    for (seed_path, expected_selector, fixture_idx) in [
        ("seeds/hinoki_decode_verify/lookup_valid", 1u8, 1usize),
        ("seeds/hinoki_decode_verify/binary_valid", 2u8, 2usize),
    ] {
        let seed = std::fs::read(seed_path).expect("read decode seed");
        assert_eq!(seed[0], expected_selector, "selector for {seed_path}");
        assert_eq!(
            &seed[1..],
            all[fixture_idx].valid_proof.as_slice(),
            "proof bytes drifted for {seed_path}"
        );
        let decoded = all[fixture_idx]
            .verifier
            .decode_proof(&seed[1..])
            .expect("seed must decode");
        assert!(
            all[fixture_idx]
                .verifier
                .verify(&all[fixture_idx].instance_refs(), &decoded),
            "seed must verify for {seed_path}"
        );
    }
}
