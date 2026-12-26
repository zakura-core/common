//! Binary encoding shared by section files and recovery witness records.

use thiserror::Error;

use crate::hash::Pool;

const MAX_NETWORK_BYTES: usize = 64;

/// Bytes that do not start or end as their format requires.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum EncodingError {
    /// The bytes end inside a field, or before everything they announce.
    #[error("the bytes end too early")]
    Truncated,
    /// Bytes follow the last field.
    #[error("{0} bytes follow the last field")]
    TrailingBytes(usize),
    /// The bytes do not start with the magic of the format.
    #[error("the bytes have another format")]
    WrongMagic,
    /// The version is not supported.
    #[error("unsupported version {0}")]
    UnsupportedVersion(u8),
    /// The network name is empty, longer than 64 bytes or not UTF-8.
    #[error("the network name is not 1 to 64 bytes of UTF-8")]
    InvalidNetworkName,
    /// The bytes are for another network.
    #[error("the bytes are for another network")]
    WrongNetwork,
    /// A pool byte is not known.
    #[error("unknown pool byte {0:#04x}")]
    UnknownPool(u8),
}

/// The fields every format starts with: its magic, its version, and the network name with its
/// length in front.
///
/// Refuses only a name too long for its length byte. Reading refuses the other wrong names.
pub fn start(magic: [u8; 4], version: u8, network: &str) -> Result<Vec<u8>, EncodingError> {
    let mut bytes = magic.to_vec();
    bytes.push(version);
    bytes.push(u8::try_from(network.len()).map_err(|_| EncodingError::InvalidNetworkName)?);
    bytes.extend(network.as_bytes());
    Ok(bytes)
}

pub fn pool_byte(pool: Pool) -> u8 {
    match pool {
        Pool::Sapling => b'S',
        Pool::Orchard => b'O',
        Pool::Ironwood => b'I',
    }
}

/// The bytes that are still to be read.
pub struct Reader<'a>(pub &'a [u8]);

impl<'a> Reader<'a> {
    /// Reads what [`start`] writes, and refuses another format, version or network.
    pub fn expect_start(
        &mut self,
        magic: [u8; 4],
        version: u8,
        network: &str,
    ) -> Result<(), EncodingError> {
        if self.array()? != magic {
            return Err(EncodingError::WrongMagic);
        }
        let found = self.u8()?;
        if found != version {
            return Err(EncodingError::UnsupportedVersion(found));
        }
        let name_len = usize::from(self.u8()?);
        if !(1..=MAX_NETWORK_BYTES).contains(&name_len) {
            return Err(EncodingError::InvalidNetworkName);
        }
        let name = std::str::from_utf8(self.take(name_len)?)
            .map_err(|_| EncodingError::InvalidNetworkName)?;
        if name != network {
            return Err(EncodingError::WrongNetwork);
        }
        Ok(())
    }

    /// Refuses bytes after the last field.
    pub fn expect_end(&self) -> Result<(), EncodingError> {
        if self.0.is_empty() {
            Ok(())
        } else {
            Err(EncodingError::TrailingBytes(self.0.len()))
        }
    }

    pub fn take(&mut self, len: usize) -> Result<&'a [u8], EncodingError> {
        let (taken, rest) = self
            .0
            .split_at_checked(len)
            .ok_or(EncodingError::Truncated)?;
        self.0 = rest;
        Ok(taken)
    }

    pub fn array<const N: usize>(&mut self) -> Result<[u8; N], EncodingError> {
        let (taken, rest) = self.0.split_first_chunk().ok_or(EncodingError::Truncated)?;
        self.0 = rest;
        Ok(*taken)
    }

    pub fn u8(&mut self) -> Result<u8, EncodingError> {
        self.array().map(|[byte]| byte)
    }

    pub fn u32(&mut self) -> Result<u32, EncodingError> {
        self.array().map(u32::from_le_bytes)
    }

    pub fn u64(&mut self) -> Result<u64, EncodingError> {
        self.array().map(u64::from_le_bytes)
    }

    pub fn pool(&mut self) -> Result<Pool, EncodingError> {
        let byte = self.u8()?;
        [Pool::Sapling, Pool::Orchard, Pool::Ironwood]
            .into_iter()
            .find(|pool| pool_byte(*pool) == byte)
            .ok_or(EncodingError::UnknownPool(byte))
    }
}
