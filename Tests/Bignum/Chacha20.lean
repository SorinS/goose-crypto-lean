-- goose-crypto's ChaCha20 (goose-crypto/bignum/chacha20.goose) as hiss
-- translated it, against RFC 8439's test vectors and goose-crypto's own
-- (its bignum/test/vectors/extra.txt and bignum/test/chacha20_vectors.goose).
-- The `example`s are proofs: the kernel evaluates the translated code
-- (`decide`; `decide +kernel` where the arrays stop the elaborator's
-- evaluation). The `#guard`s are evaluated by the compiler when the file
-- is checked.

import GooseCrypto.Bignum.Chacha20

open GooseCrypto.Bignum.Chacha20

namespace Tests.Bignum.Chacha20

/-- Bytes from hex text. -/
def unhex (s : String) : Array UInt8 := Id.run do
  let digit (c : Char) : Nat :=
    if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10
  let cs := s.toList.toArray
  let mut out := #[]
  for i in [0:cs.size / 2] do
    out := out.push (16 * digit cs[2 * i]! + digit cs[2 * i + 1]!).toUInt8
  return out

-- RFC 8439 §2.1.1: the quarter round.
example : chacha_qr 0x11111111 0x01020304 0x9b8d6f43 0x01234567 =
    (0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb) := by decide

-- RFC 8439 §2.3.2: the state for key 00..1f, block 1 and nonce
-- 000000090000004a00000000; the state after the twenty rounds; the block.
def state : Array UInt32 := #[
  0x61707865, 0x3320646e, 0x79622d32, 0x6b206574,
  0x03020100, 0x07060504, 0x0b0a0908, 0x0f0e0d0c,
  0x13121110, 0x17161514, 0x1b1a1918, 0x1f1e1d1c,
  0x00000001, 0x09000000, 0x4a000000, 0x00000000]

def afterRounds : Array UInt32 := #[
  0x837778ab, 0xe238d763, 0xa67ae21e, 0x5950bb2f,
  0xc4f2d0c7, 0xfc62bb2f, 0x8fa018fc, 0x3f5ec7b7,
  0x335271c2, 0xf29489f3, 0xeabda8fc, 0x82e46ebd,
  0xd19c12b4, 0xb04e16de, 0x9e83d0cb, 0x4e3c50a2]

def block : Array UInt32 := #[
  0xe4e7f110, 0x15593bd1, 0x1fdd0f50, 0xc47120a3,
  0xc7f4d1c7, 0x0368c033, 0x9aaa2204, 0x4e6cd4c3,
  0x466482d2, 0x09aa9f07, 0x05d7c214, 0xa2028bd9,
  0xd19c12b5, 0xb94e16de, 0xe883d0cb, 0x4e3c50a2]

example : chacha_rounds state = .ok afterRounds := by decide +kernel

/-- Block j of chacha20_blocks4's keystream: its word w is at 4 * w + j. -/
def lane (ks : Array UInt32) (j : Nat) : Array UInt32 :=
  (Array.range 16).map fun w => ks[4 * w + j]!

-- The four-block kernel from block 1: its first block is RFC 8439's.
example : (chacha20_blocks4 state 1 (Array.replicate 64 0)).map (lane · 0) = .ok block := by
  decide +kernel

-- Its block j is block 1 + j: what the kernel gives when started there.
#guard (List.range 4).all fun j =>
  (chacha20_blocks4 state 1 (Array.replicate 64 0)).map (lane · j) ==
    (chacha20_blocks4 state (1 + j.toUInt32) (Array.replicate 64 0)).map (lane · 0)

-- HChaCha20 (draft-irtf-cfrg-xchacha §2.2.1; goose-crypto's extra.txt).
def key : Array UInt8 := unhex "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"

#guard hchacha20 key (unhex "000000090000004a0000000031415927") ==
  .ok (unhex "82413b4227b27bfed30e42508a877d73a0f9e4d58a74a853c12ec41326d3ecdc")

-- XChaCha20's subkey is HChaCha20's over the nonce's first 16 bytes, and
-- its 12-byte nonce is four zeros and the nonce's last 8.
#guard match hchacha20 key (unhex "404142434445464748494a4b4c4d4e4f"),
    xchacha_keys key (unhex "404142434445464748494a4b4c4d4e4f5051525354555657") with
  | .ok sub, .ok (sub', n12) => sub == sub' && n12 == unhex "000000005051525354555657"
  | _, _ => false

-- The 32-bit counter never wraps (goose-crypto's chacha20_vectors.goose).
example : chacha20_fits 0xffffffff 64 = .ok true := by decide
example : chacha20_fits 0xffffffff 65 = .ok false := by decide
example : chacha20_fits 0 (-1) = .ok false := by decide
example : chacha20_fits 0 274877906944 = .ok true := by decide     -- 2^32 blocks
example : chacha20_fits 1 274877906944 = .ok false := by decide

-- RFC 8439 §2.5.2: Poly1305's r, clamped, in limbs of 44, 44 and 42 bits;
-- and s, in two words.
def polyKey : Array UInt8 := unhex "85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b"

#guard match poly1305_init polyKey with
  | .ok st =>
    st.r[0]!.toNat + st.r[1]!.toNat * 2 ^ 44 + st.r[2]!.toNat * 2 ^ 88 == 0x806d5400e52447c036d555408bed685 &&
      st.s[0]!.toNat + st.s[1]!.toNat * 2 ^ 64 == 0x1bf54941aff6bf4afdb20dfb8a800301
  | .error _ => false

end Tests.Bignum.Chacha20
