//! With `device-key`, keys are read and written through `DeviceKey` alone.
#![cfg(feature = "device-key")]

use std::marker::PhantomData;

use hinoki::{BinaryCircuit, DeviceKey, HinokiKey, InstanceShape, InstanceValue};

/// Tells whether `T` has serde's impls: the inherent constants below take
/// the place of [`Neither`]'s where `T` meets their bounds.
struct Serde<T>(PhantomData<T>);

trait Neither {
    const SERIALIZE: bool = false;
    const DESERIALIZE: bool = false;
}

impl<T> Neither for Serde<T> {}

impl<T: serde::Serialize> Serde<T> {
    const SERIALIZE: bool = true;
}

impl<T: serde::de::DeserializeOwned> Serde<T> {
    const DESERIALIZE: bool = true;
}

// Serde reaches a key only inside `DeviceKey::to_bytes` and
// `DeviceKey::from_bytes`. With impls of their own, the public key types
// could be read around the checks `from_bytes` makes, and written from keys
// that aren't in device form, which lose the fields a device key leaves out.
#[test]
fn key_types_have_no_serde_impls() {
    macro_rules! impls {
        ($($type:ty),*) => {
            [$((
                stringify!($type),
                Serde::<$type>::SERIALIZE,
                Serde::<$type>::DESERIALIZE,
            )),*]
        };
    }
    let keys = impls!(
        HinokiKey,
        DeviceKey,
        BinaryCircuit,
        InstanceShape,
        InstanceValue
    );
    for (name, serialize, deserialize) in keys {
        assert!(!serialize && !deserialize, "{name}");
    }
    // The constants do tell a type that has the impls.
    assert_eq!(impls!(u8), [("u8", true, true)]);
}
