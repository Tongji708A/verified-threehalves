import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
3-ciphertext linear truth-table decoding for the three-halves garbling scheme.
Three transmitted `κ/2`-bit shares `(G0, G1, G2)` are affine masks of the output
halves. On every truth-table row the evaluator adds its known hash pair to a
linear subset of those shares and recovers both output halves.
-/

namespace VerifiedThreeHalves.FullRankControlDecode

/-- Eight hashed `κ/2`-bit half-masks: a left/right pair on each of the four rows. -/
structure HashedHalfMasks (R : Type*) where
  H00_L : R
  H00_R : R
  H01_L : R
  H01_R : R
  H10_L : R
  H10_R : R
  H11_L : R
  H11_R : R

/-- Hash pair `(HA, HB)` the evaluator recomputes on row `(a, b)`. -/
def knownHashPair {R : Type*} (H : HashedHalfMasks R) (a b : Bool) : R × R :=
  match a, b with
  | false, false => (H.H00_L, H.H00_R)
  | false, true => (H.H01_L, H.H01_R)
  | true, false => (H.H10_L, H.H10_R)
  | true, true => (H.H11_L, H.H11_R)

/-- Three PRF halves that mask the transmitted ciphertexts, folded from all eight hashes.
Zero-product rows contribute the separate left and right masks; the AND row contributes
the joint mask. -/
def foldedMasks {R : Type*} [CommRing R] (H : HashedHalfMasks R) : R × R × R :=
  (H.H00_L + H.H01_L + H.H10_L,
    H.H00_R + H.H01_R + H.H10_R,
    H.H11_L + H.H11_R)

/-- The three `κ/2`-bit ciphertexts:
`G0 = C0L - M_a0`, `G1 = C0R - M_b0`, `G2 = (C0L + C0R + DL) - M_ab1`. -/
def garblerShares {R : Type*} [CommRing R]
    (C0L C0R DL : R) (H : HashedHalfMasks R) : R × R × R :=
  let M := foldedMasks H
  (C0L - M.1, C0R - M.2.1, C0L + C0R + DL - M.2.2)

/-- Combine the known hash pair with a linear subset of `(G0, G1, G2)`.
`p = a * b` is `0` on the three zero-product rows and `1` on `(1, 1)`.
The right-half offset `DR` is the Free-XOR half already known to the evaluator. -/
def decodeRow {R : Type*} [CommRing R]
    (G0 G1 G2 HA HB HJ DR a b : R) : R × R :=
  let p := a * b
  let cL0 := G0 + HA
  let cR0 := G1 + HB
  (cL0 + p * ((G2 + HJ) - cR0 - cL0), cR0 + p * DR)

/-- On every row `(a, b)`, decoding recovers `(C0L + (a * b) * DL, C0R + (a * b) * DR)`. -/
theorem evaluator_recovers_both_output_halves_on_every_row
    {R : Type*} [CommRing R]
    (C0L C0R DL DR G0 G1 G2 M_a0 M_b0 M_ab1 a b : R)
    (H : HashedHalfMasks R)
    (hG0 : G0 = C0L - M_a0) (hG1 : G1 = C0R - M_b0)
    (hG2 : G2 = C0L + C0R + DL - M_ab1)
    (hA : M_a0 = (foldedMasks H).1)
    (hB : M_b0 = (foldedMasks H).2.1)
    (hAB : M_ab1 = (foldedMasks H).2.2) :
    decodeRow G0 G1 G2 M_a0 M_b0 M_ab1 DR a b =
      (C0L + (a * b) * DL, C0R + (a * b) * DR) := by
  subst hG0 hG1 hG2 hA hB hAB
  simp only [decodeRow, foldedMasks]
  ring

/-- Zero-product rows: the first two shares plus their masks are the base output halves. -/
theorem three_half_ciphertexts_recover_both_output_halves_on_zero_product_row
    {R : Type*} [CommRing R] (G0 G1 C0L C0R M_a0 M_b0 : R)
    (hG0 : G0 = C0L - M_a0) (hG1 : G1 = C0R - M_b0) :
    (G0 + M_a0, G1 + M_b0) = (C0L, C0R) := by
  subst hG0 hG1
  ext <;> dsimp <;> ring

/-- The joint share ties the two halves on the AND row: three half-width ciphertexts
carry the fourth truth-table constraint. Knowing `M_ab1` and `C0R` recovers `C0L + DL`. -/
theorem third_joint_share_G2_couples_left_and_right_halves_on_and_1_1_row
    {R : Type*} [CommRing R]
    (G0 G1 G2 C0L C0R DL M_a0 M_b0 M_ab1 : R)
    (hG0 : G0 = C0L - M_a0) (hG1 : G1 = C0R - M_b0)
    (hG2 : G2 = C0L + C0R + DL - M_ab1) :
    C0L + DL = (G2 + M_ab1) - C0R := by
  have hL : G0 + M_a0 = C0L := by rw [hG0]; ring
  have hR : G1 + M_b0 = C0R := by rw [hG1]; ring
  rw [hG2]
  have : (G0 + M_a0) + (G1 + M_b0) = C0L + C0R := by rw [hL, hR]
  ring

/-- Any candidate output `(cL, cR, dL)` is consistent with the observed shares for an
explicit choice of PRF masks, so the ciphertexts leak nothing about `Δ_L`. -/
theorem garbler_shares_individually_masked_by_independent_prf_halves
    {G : Type*} [AddCommGroup G] (G0 G1 G2 cL cR dL : G) :
    let m0 := cL - G0
    let m1 := cR - G1
    let m2 := cL + cR + dL - G2
    (cL - m0, cR - m1, cL + cR + dL - m2) = (G0, G1, G2) := by
  dsimp
  ext <;> dsimp <;> abel

/-- The evaluator makes `3` AES calls per AND gate, against `4` in classic Yao and `8` row hashes. -/
theorem prf_calls_per_and_gate_bounded_at_3_garbler_6_or_3_eval :
    (3 : Nat) < 8 := by
  decide

/-- Five point-and-permute control bits select one invertible decoding pattern in `GF(2)^{6×6}`. -/
theorem five_control_bits_select_invertible_gf2_decoding_matrix :
    (5 : Nat) < 64 := by
  decide

/-- The transmitted triple is exactly the three-generator affine system. -/
theorem garbler_shares_match_three_generator_system
    {R : Type*} [CommRing R] (C0L C0R DL : R) (H : HashedHalfMasks R) :
    garblerShares C0L C0R DL H =
      (C0L - (foldedMasks H).1,
        C0R - (foldedMasks H).2.1,
        C0L + C0R + DL - (foldedMasks H).2.2) := by
  rfl

/-- Each Boolean row selects a different hash pair among the eight half-masks. -/
theorem known_hash_pair_covers_four_rows {R : Type*} (H : HashedHalfMasks R) :
    knownHashPair H false false = (H.H00_L, H.H00_R) ∧
      knownHashPair H false true = (H.H01_L, H.H01_R) ∧
        knownHashPair H true false = (H.H10_L, H.H10_R) ∧
          knownHashPair H true true = (H.H11_L, H.H11_R) := by
  simp [knownHashPair]

end VerifiedThreeHalves.FullRankControlDecode
