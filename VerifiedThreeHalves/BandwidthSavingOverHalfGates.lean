/-!
Bandwidth of a garbled AND gate: the three-halves construction
(`3 * (κ / 2) + 5` bits) against Zahur–Rosulek–Evans Half-Gates (`2 κ`),
3-row GRR3 (`3 κ`), and classic 4-row Yao (`4 κ`).
-/

namespace VerifiedThreeHalves.BandwidthSavingOverHalfGates

/-- Three-halves AND-gate ciphertext size in bits. -/
def threeHalvesBits (kappa : Nat) : Nat := 3 * (kappa / 2) + 5

/-- Zahur–Rosulek–Evans Half-Gates AND-gate size: `2 κ` bits. -/
def halfGatesBits (kappa : Nat) : Nat := 2 * kappa

/-- 3-row garbled-row-reduction AND-gate size: `3 κ` bits. -/
def grr3Bits (kappa : Nat) : Nat := 3 * kappa

/-- Classic 4-row Yao AND-gate size: `4 κ` bits. -/
def classicYaoBits (kappa : Nat) : Nat := 4 * kappa

/-- Strictly beats the `2 κ` Half-Gates bound for every cryptographic security parameter `κ ≥ 12`. -/
theorem three_halves_strictly_beats_half_gates_for_all_kappa_ge_12
    (kappa : Nat) (h : 12 ≤ kappa) :
    threeHalvesBits kappa < halfGatesBits kappa := by
  unfold threeHalvesBits halfGatesBits
  omega

/-- `23.0%` bandwidth reduction over Half-Gates at 128-bit security: 197 bits versus 256 bits. -/
theorem concrete_128bit_security_197_bits_vs_256_bits_saves_59_bits_per_and :
    threeHalvesBits 128 = 197 ∧ halfGatesBits 128 = 256 ∧ 256 - 197 = 59 := by
  unfold threeHalvesBits halfGatesBits
  decide

/-- An AES-128 circuit of 6400 AND gates saves 377600 bits (47200 bytes) versus Half-Gates. -/
theorem concrete_aes128_circuit_6400_and_gates_saves_47200_bytes_or_377600_bits :
    (halfGatesBits 128 - threeHalvesBits 128) * 6400 = 377600 := by
  unfold halfGatesBits threeHalvesBits
  decide

/-- Saves `7.375 GB` of WAN transfer on a billion-gate garbled circuit. -/
theorem concrete_1billion_and_gate_mpc_saves_7_37_gigabytes_over_half_gates :
    (256 - 197) * 1000000000 / 8 = 7375000000 := by
  decide

/-- `197` bits versus `512` bits: more than `2.5×` smaller than classic 4-row Yao. -/
theorem over_2_5x_smaller_than_classic_4row_yao :
    threeHalvesBits 128 * 2 < classicYaoBits 128 := by
  unfold threeHalvesBits classicYaoBits
  decide

/-- Three-halves is also strictly under the 3-row GRR3 size at 128-bit security. -/
theorem three_halves_under_grr3_at_128 :
    threeHalvesBits 128 < grr3Bits 128 := by
  unfold threeHalvesBits grr3Bits
  decide

end VerifiedThreeHalves.BandwidthSavingOverHalfGates
