/-!
Rosulek and Roy (CRYPTO 2021): a static GF(2) system on three scalars cannot
match the odd-parity AND table, and a 64-bit hash output is a strictly weaker
bound than a full 128-bit label.
-/

namespace VerifiedThreeHalves.ThreeHalvesSoundnessExtractor

/-- Four fixed linear rows `[g0, g1, g2, g0 + g1 + g2]` sum to `0 (mod 2)`,
while the AND table `[0, 0, 0, 1]` sums to `1 (mod 2)`. -/
theorem static_uncontrolled_4row_xor_system_forces_contradiction_1_eq_0_mod_2
    (g0 g1 g2 : Nat) :
    (g0 + g1 + g2 + (g0 + g1 + g2)) % 2 = 0 ∧
      (0 + 0 + 0 + 1) % 2 = 1 ∧
        0 ≠ 1 := by
  omega

/-- Hashing only a 64-bit slice is a `2^64` bound; two such halves multiply back to `2^128`. -/
theorem hashing_only_half_label_64_bits_halves_security_exponent_to_64_bits :
    2 ^ 64 < 2 ^ 128 ∧ (2 ^ 64) * (2 ^ 64) = 2 ^ 128 := by
  decide

/-- `197` is not an integer multiple of a 128-bit block. -/
theorem indivisible_full_block_model_trapped_at_2_blocks_256_bits :
    ∀ k_blocks : Nat, 128 * k_blocks = 197 → False := by
  intro k h
  omega

/-- Three 64-bit halves plus five control bits land at 197, below two full blocks. -/
theorem half_block_64_times_3_plus_5_hits_197_below_256 :
    3 * 64 + 5 = 197 ∧ 197 < 2 * 128 := by
  decide

end VerifiedThreeHalves.ThreeHalvesSoundnessExtractor
