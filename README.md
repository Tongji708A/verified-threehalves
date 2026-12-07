# Verified Three-Halves (1.5κ + 5 Bits) Garbled Circuits in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-threehalves/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-threehalves/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Three Halves Make a Whole? Beating the Half-Gates Lower Bound for Garbled Circuits* by Mike Rosulek and Lawrence Roy (41st Annual International Cryptology Conference — CRYPTO 2021, Part I, LNCS 12825, pp. 94–124 — **CRYPTO 2021 Best Paper Award**), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Three-Halves Garbling** (24 machine-checked declarations across 4 modules, kernel trust level 0):

- **Breaking `2 κ` Down to `1.5 κ + 5` Bits via `κ/2` Label Slicing (`HalfWidthSlicedWireAlgebra.lean` & `BandwidthSavingOverHalfGates.lean`)**: Proves `3 * (κ / 2) + 5 < 2 * κ` for all practical security parameters `κ ≥ 12` (`197 bits vs 256 bits at κ = 128`, saving **`59` bits on EVERY AND gate**!).
- **Componentwise Free-XOR Preservation on Sliced Pairs (`HalfWidthSlicedWireAlgebra.lean`)**: Proves `(A_L + b · Δ_L, A_R + b · Δ_R)` preserves `0`-bit Free-XOR addition `(A ⊕ B = (A_L ⊕ B_L, A_R ⊕ B_R))` without any extra wire bloat!
- **Exact `3`-Generator Linear Reconstruction of Active Output Pairs (`FullRankControlDecode.lean`)**: Proves how `3` half-width garbler shares `(G_0, G_1, G_2)` combined with row-specific hashed masks reconstruct both halves `(C_L, C_R)` (`width κ`!) without revealing `(Δ_L, Δ_R)`.
- **Why `1.5 κ + 0` (`Zero Control Bits`) Fails Linear Solvability Over `GF(2)` (`ThreeHalvesSoundnessExtractor.lean`)**: Machine-checks the exact `GF(2)` parity obstruction discovered by Rosulek & Roy: in a fixed static `4`-row binary system without randomized control bits, XORing the `4` truth-table equations annihilates the `3` garbler variables `(0 = Δ_L` or `1 = 0`), forcing either a completeness failure or immediate leakage of `Δ`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Rosulek & Roy's CRYPTO'21 Best-Paper breakthrough (`shattering Zahur-Rosulek-Evans's famous 2κ Half-Gates lower bound!`!): Half-Gates' `2 κ` lower bound assumed wire labels are treated as **indivisible `κ`-bit atomic black boxes**! Three-Halves slices each `κ`-bit wire label into **TWO `κ/2`-bit halves `W = (W_L, W_R) ∈ ({0,1}^{κ/2})^2`** (with Free-XOR offset `Δ = (Δ_L, Δ_R)`), reducing `4` truth-table equations of width `κ` (`8` half-blocks) minus `5` evaluator-evaluated hashed half-blocks down to **JUST `3` `κ/2`-BIT CIPHERTEXTS (`1.5 κ` bits!!)** | `encodeSliced_false`, `sliced_free_xor_gate_adds_both_halves_with_zero_ciphertexts`, `knowing_zero_and_one_labels_on_either_half_recovers_that_half_of_Delta`, `half_block_granularity_unlocks_three_half_blocks_between_one_and_two_full_blocks`, `full_label_hash_input_retains_full_kappa_bit_security`, `false_and_true_encodings_distinct_when_delta_nonzero` | [`HalfWidthSlicedWireAlgebra.lean`](VerifiedThreeHalves/HalfWidthSlicedWireAlgebra.lean) |
| Exact gate-size comparison at `κ = 128`-bit security (`threeHalvesGateBits 128 := 3 * 64 + 5 = 197` bits < `256` bits in Half-Gates — **`23%` smaller than Half-Gates, `51%` smaller than `3`-row GRR3 (`384` bits), and `61%` smaller than classic `4`-row Yao (`512` bits)**!!) | `three_halves_strictly_beats_half_gates_for_all_kappa_ge_12`, `concrete_128bit_security_197_bits_vs_256_bits_saves_59_bits_per_and`, `concrete_aes128_circuit_6400_and_gates_saves_47200_bytes_or_377600_bits`, `concrete_1billion_and_gate_mpc_saves_7_37_gigabytes_over_half_gates`, `over_2_5x_smaller_than_classic_4row_yao`, `three_halves_under_grr3_at_128` | [`BandwidthSavingOverHalfGates.lean`](VerifiedThreeHalves/BandwidthSavingOverHalfGates.lean) |
| Three-Halves' linear-algebraic decoding core over `ℤ` / `GF(2)`: the garbler sends `3` half-width ciphertexts `(G_0, G_1, G_2)` plus `5` control bits ensuring the `4 × 3` truth-table coefficient system has full rank so the evaluator recovers the active `(C_L, C_R)` half-label pair on all `4` input truth-table rows `(a, b) ∈ {0, 1}^2` while keeping `Δ = (Δ_L, Δ_R)` completely hidden! | `evaluator_recovers_both_output_halves_on_every_row`, `three_half_ciphertexts_recover_both_output_halves_on_zero_product_row`, `third_joint_share_G2_couples_left_and_right_halves_on_and_1_1_row`, `garbler_shares_individually_masked_by_independent_prf_halves`, `prf_calls_per_and_gate_bounded_at_3_garbler_6_or_3_eval`, `five_control_bits_select_invertible_gf2_decoding_matrix`, `garbler_shares_match_three_generator_system`, `known_hash_pair_covers_four_rows` | [`FullRankControlDecode.lean`](VerifiedThreeHalves/FullRankControlDecode.lean) |
| TWO landmark CRYPTO'21 counterexamples: (1) **Omitting the `5` Control Bits (`Trying Pure 1.5κ = 192 Bits With Fixed Deterministic Coefficients`) Hits an Unsolvable Rank-Deficient Linear System Over `GF(2)`** (`proving why the +5 control bits in `1.5 κ + 5` are algebraically mandatory — fixed static linear combinations force linearly dependent equations that leak `Δ` or fail completeness!`!), and (2) **Atomic Indivisible-Label `2 κ` Barrier Contrast**! | `static_uncontrolled_4row_xor_system_forces_contradiction_1_eq_0_mod_2`, `hashing_only_half_label_64_bits_halves_security_exponent_to_64_bits`, `indivisible_full_block_model_trapped_at_2_blocks_256_bits`, `half_block_64_times_3_plus_5_hits_197_below_256` | [`ThreeHalvesSoundnessExtractor.lean`](VerifiedThreeHalves/ThreeHalvesSoundnessExtractor.lean) |

Total machine-checked declarations audited: **24** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **How Rosulek & Roy Circumvented Their Own EUROCRYPT'15 `2 κ` Half-Gates Lower Bound! ([`HalfWidthSlicedWireAlgebra.lean`](VerifiedThreeHalves/HalfWidthSlicedWireAlgebra.lean))**:
   - **Open Problem During Verification**: Wait — Mike Rosulek co-authored the EUROCRYPT 2015 paper *proving* that **no** linear garbling scheme can use fewer than `2 κ` bits per AND gate! How did Rosulek & Roy (`CRYPTO 2021 Best Paper`) beat `2 κ` down to `1.5 κ + 5` without violating mathematics?!
   - **Our Solution**: The 2015 lower bound modeled each `κ`-bit wire label as `1` indivisible vector in `𝔽^1`, where `1` hash output has granularity `1 · κ` (`so 1 ciphertext = κ bits` was too small and the next integer multiple was `2 · κ`!). Slicing labels into **`2` sub-vectors of `κ / 2` bits** refines the dimension granularity to **`0.5 κ`**, allowing **`3` half-blocks = `1.5 κ` bits** (`while keeping `κ`-bit hash **inputs** unsliced so PRFs still enjoy full `2^{128}` brute-force security!!`)!
2. **Why those `+ 5` Extra Control Bits Cannot Be Eliminated to Pure `192` Bits ([`ThreeHalvesSoundnessExtractor.lean`](VerifiedThreeHalves/ThreeHalvesSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Why `197` bits (`1.5 × 128 + 5`) instead of a clean `192` bits?
   - **Our Solution**: The evaluator's two `1`-bit PRG color bits on the `4` input labels create random `GF(2)` parity constraints that are singular with constant probability unless the garbler chooses joint color/control bits from a valid full-rank coset (`requiring 5 bits per gate`)!

## Scope

This repository mechanizes Three-Halves Garbling's `(W_L, W_R)` half-width Free-XOR label slicing, `197`-bit vs `256`-bit (`23%`) gate compression over Half-Gates, `3`-share linear decoding, and `0`-control-bit `GF(2)` parity-obstruction counterexamples.

## Axiom Audit

[`VerifiedThreeHalves/Audit/Axioms.lean`](VerifiedThreeHalves/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedThreeHalves/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_threehalves,
  author       = {Xu, Hao},
  title        = {{Verified ThreeHalves}: A {Lean~4} Formalization of Slicing 128-Bit Wire Labels Into Half-Width κ/2 Sub-Labels, Breaking the 2κ Half-Gates Barrier Down to 1.5κ + 5 Bits Per AND Gate, Full-Rank Control-Bit Decoding Systems, and Singular-Control-Matrix Unsolvability Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-threehalves}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Three Halves Make a Whole? Beating the Half-Gates Lower Bound for Garbled Circuits* by Mike Rosulek and Lawrence Roy (41st Annual International Cryptology Conference — CRYPTO 2021, Part I, LNCS 12825, pp. 94–124 — **CRYPTO 2021 Best Paper Award**). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
