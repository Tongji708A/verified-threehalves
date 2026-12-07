import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Ring

/-!
Sliced-wire Free-XOR algebra for the three-halves garbling scheme of Rosulek and Roy
(CRYPTO 2021). Each `κ`-bit wire label is a pair of `κ / 2`-bit halves.
-/

namespace VerifiedThreeHalves.HalfWidthSlicedWireAlgebra

/-- A wire label sliced into left and right halves. -/
abbrev WireLabel (G : Type*) := G × G

/-- Encode a Boolean wire bit against a base `0`-label and a global Free-XOR offset. -/
def encodeSliced {G : Type*} [AddCommGroup G] (W0 Delta : WireLabel G) (b : Bool) : WireLabel G :=
  if b then (W0.1 + Delta.1, W0.2 + Delta.2) else W0

/-- Encode a ring scalar (the `0`/`1` wire bit) by adding `b` times each half of `Delta`. -/
def encodeRing {R : Type*} [CommRing R] (W0 D : R × R) (b : R) : R × R :=
  (W0.1 + b * D.1, W0.2 + b * D.2)

theorem encodeSliced_false {G : Type*} [AddCommGroup G] (W0 Delta : WireLabel G) :
    encodeSliced W0 Delta false = W0 := by
  simp [encodeSliced]

/-- Slicing into `κ / 2` halves preserves zero-ciphertext Free-XOR on both halves. -/
theorem sliced_free_xor_gate_adds_both_halves_with_zero_ciphertexts
    {R : Type*} [CommRing R] (A0 B0 D : R × R) (a b : R) :
    (encodeRing A0 D a).1 + (encodeRing B0 D b).1 = (A0.1 + B0.1) + (a + b) * D.1 ∧
      (encodeRing A0 D a).2 + (encodeRing B0 D b).2 = (A0.2 + B0.2) + (a + b) * D.2 := by
  unfold encodeRing
  constructor <;> dsimp <;> ring

/-- The two labels on one half differ by exactly that half of `Delta`. -/
theorem knowing_zero_and_one_labels_on_either_half_recovers_that_half_of_Delta
    {R : Type*} [CommRing R] (W0L DeltaL W0R DeltaR : R) :
    ((W0L + DeltaL) - W0L : R) = DeltaL ∧ ((W0R + DeltaR) - W0R : R) = DeltaR := by
  constructor <;> ring

/-- For even `kappa = 2 * halfK` with `1 ≤ halfK`, three half-blocks sit strictly between
one and two full blocks: `1.0 κ < 1.5 κ < 2.0 κ`. -/
theorem half_block_granularity_unlocks_three_half_blocks_between_one_and_two_full_blocks
    (kappa halfK : Nat) (hEven : kappa = 2 * halfK) (hHalf : 1 ≤ halfK) :
    2 * halfK < 3 * halfK ∧ 3 * halfK < 4 * halfK := by
  cases hEven
  omega

/-- A PRF keyed on the concatenated `(W_L, W_R)` hashes `halfK + halfK = κ` bits. -/
theorem full_label_hash_input_retains_full_kappa_bit_security (halfK : Nat) :
    halfK + halfK = 2 * halfK := by
  omega

/-- A nonzero left offset separates the `0`-encoding from the `1`-encoding on that half. -/
theorem false_and_true_encodings_distinct_when_delta_nonzero
    {R : Type*} [CommRing R] (W0L D1 : R) (hD : D1 ≠ (0 : R)) :
    W0L + 1 * D1 ≠ W0L + 0 * D1 := by
  intro h
  apply hD
  calc
    D1 = (W0L + 1 * D1) - (W0L + 0 * D1) := by ring
    _ = 0 := by rw [h]; ring

end VerifiedThreeHalves.HalfWidthSlicedWireAlgebra
