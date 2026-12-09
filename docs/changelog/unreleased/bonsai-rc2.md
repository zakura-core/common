## zakura-transparent

### Changed

- Updated `zpq-blake2-160` to 0.4.0-rc.2, pinned to its release tag until it
  is published. Bonsai now takes the signing context itself and binds it to
  the message as FIPS 205 pure SLH-DSA does: a zero byte, the context length,
  the context, then the message. `pq::bonsai::SigningKey::sign` and
  `pq::bonsai::verify` keep their signatures and pass the context through
  instead of prefixing it, so every PQ signature changes. The release also
  derives different keys from the same seeds, so PQ public keys change, and
  with them the output commitments and addresses made from them. Keep the
  previous implementation to restore earlier keys and verify their
  signatures, and give new keys a fresh public seed
  ([#PR](https://github.com/zakura-core/common/pull/PR)).

## zakura-primitives

### Changed

- External PQ signers pass `PqSigningRequest::digest` and
  `PqSigningRequest::signing_context` to Bonsai's `sign(message, context)`
  separately instead of prefixing the context to the digest
  ([#PR](https://github.com/zakura-core/common/pull/PR)).
