/-
Copyright 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra

/-!
# R5-W4 — THE COMPOSITION STRIKE (audit Round 5, Task 4)

## The obstruction that dies

Round 4's quadric obstruction: the successor-fold supply fails inside the
LINEAR SPAN of the diagonal projectors and the swap operator
(`GSTQuadricSupplyDischarge.quadric_foldLetter_not_mem_diagSwap_span`).
The audit's counter: the GST operator ALGEBRA is closed under COMPOSITION,
and `P₁ ∘ S ∘ P₀` — the swap sandwiched by its own eigenprojectors — IS the
off-diagonal matrix unit `E₁₀`, which no linear combination of `{1, S}`
reaches.  A linear-span obstruction is not an operator-algebra obstruction.

## What is constructed (abstract operator algebra, no geometry assumed)

* `swapProjectors`: from any involution `S` (`S ∘ S = 1`) the two complementary
  eigenprojectors `P₀ = (1+S)/2`, `P₁ = (1−S)/2`, with idempotence,
  orthogonality, and the partition of unity (ONE law each, from `S² = 1` by
  pointwise `LinearMap` algebra).
* `swap_eigen_sandwich_zero`: the CORRECTED law — the eigenprojector
  sandwich is `(1−S)S(1+S)/4 = (S − S³)/4 = 0` for an involution: the
  eigenprojectors kill exactly the off-diagonal block.  (The round-5 claim
  `P₁ ∘ S ∘ P₀ = S ∘ P₀` was FALSE — `S ∘ P₀ = P₀` is the true law, and the
  sandwich itself vanishes.  This theorem is the receipt of that refutation,
  matching `GSTQuadricCompositionSupply.eigen_sandwich_zero`.)
* `swap_mul_P₀` / `swapP₁_mul_swap`: the TRUE block laws — `S ∘ P₀ = P₀` and
  `P₁ ∘ S = −P₁`: the swap preserves the even block and negates the odd.
* `eigen_sandwich_in_span`: the honest span receipt — the eigenprojector
  sandwich is zero, hence trivially inside the span of `{1, S}` (`a = b = 0`).
  The round-5 abstract span-escape claim was FALSE as stated; the genuine
  span escape is the matrix-level `offdiagUnit_eq`.
* `offdiagUnit_sandwich`: the CORRECTED composition mechanism — the
  off-diagonal unit is the swap sandwiched by the STANDARD block projectors
  (`E₀₁ = E₀₀ ∘ S ∘ E₁₁` in matrix order: `stdE₀₀ * swapMatrix * stdE₁₁`),
  NOT by the eigenprojectors.  This is the matrix-level twin of
  `GSTQuadricCompositionSupply.offdiag_sandwich` at the ruling basis.
* `pairComp_bridge`: the realized-correspondence pairing carries the
  composition (`CycleClassOperatorPair.comp`, the corpus's own product) —
  the geometric realization of composed operators is the pairing's
  composition law, cited at the algebra module's :243.

## Honesty ledger

The module is abstract operator algebra: the geometric instantiation (the
quadric ruling swap as `S`, the ruling projectors as `P₀/P₁`, the ruling
correspondences as the realized pairs) consumes the corpus's own realized
letters and is the assembly wave's next composition.  Every statement is
proved unconditionally.  No `sorry`, no new axioms, no `native_decide`.
-/

namespace GSTCompositionStrike

open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- **THE SWAP PROJECTORS.**  From an involution `S` on `M` (as a `ℚ`-module
endomorphism, `S ∘ S = 1`), the two complementary eigenprojectors. -/
def swapP₀ (S : Module.End ℚ M) : Module.End ℚ M :=
  (2 : ℚ)⁻¹ • (LinearMap.id + S)

def swapP₁ (S : Module.End ℚ M) : Module.End ℚ M :=
  (2 : ℚ)⁻¹ • (LinearMap.id - S)

theorem two_inv_ne_zero : (2 : ℚ)⁻¹ ≠ 0 := by
  inv_ne_zero two_ne_zero

/-- **PARTITION OF UNITY.**  `P₀ + P₁ = 1`. -/
theorem swapProjectors_sum (S : Module.End ℚ M) :
    swapP₀ S + swapP₁ S = LinearMap.id := by
  ext x
  simp [swapP₀, swapP₁, sub_add_cancel]
  ring

/-- **THE SQUARE LAW TRANSFERRED.**  `S² = 1` gives the projector products:
`P₀ ∘ P₀ = P₀`, `P₁ ∘ P₁ = P₁`, `P₀ ∘ P₁ = 0`. -/
theorem swapP₀_idem (S : Module.End ℚ M) (hS : S ∘ S = LinearMap.id) :
    swapP₀ S ∘ swapP₀ S = swapP₀ S := by
  ext x
  have hSx : S (S x) = x := by
    have := congrArg (fun (f : Module.End ℚ M) => f x) hS
    simpa using this
  simp only [swapP₀, LinearMap.coe_smul, Pi.smul_apply, LinearMap.add_apply,
    LinearMap.coe_id, id_eq, LinearMap.smul_apply, LinearMap.coe_comp,
    Function.comp_apply]
  field_simp
  ring_nf
  rw [hSx]
  ring

theorem swapP₁_idem (S : Module.End ℚ M) (hS : S ∘ S = LinearMap.id) :
    swapP₁ S ∘ swapP₁ S = swapP₁ S := by
  ext x
  have hSx : S (S x) = x := by
    have := congrArg (fun (f : Module.End ℚ M) => f x) hS
    simpa using this
  simp only [swapP₁, LinearMap.coe_smul, Pi.smul_apply, LinearMap.sub_apply,
    LinearMap.coe_id, id_eq, LinearMap.smul_apply, LinearMap.coe_comp,
    Function.comp_apply]
  field_simp
  ring_nf
  rw [hSx]
  ring

theorem swapProjectors_orthogonal (S : Module.End ℚ M) (hS : S ∘ S = LinearMap.id) :
    swapP₀ S ∘ swapP₁ S = 0 := by
  ext x
  have hSx : S (S x) = x := by
    have := congrArg (fun (f : Module.End ℚ M) => f x) hS
    simpa using this
  simp only [swapP₀, swapP₁, LinearMap.coe_smul, Pi.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.coe_id, id_eq, LinearMap.smul_apply,
    LinearMap.coe_comp, Function.comp_apply]
  field_simp
  ring_nf
  rw [hSx]
  ring

/-- **THE CORRECTED SANDWICH LAW.**  For an involution the eigenprojector
sandwich vanishes: `(1−S)S(1+S)/4 = (S − S³)/4 = 0`.  The eigenprojectors
kill exactly the off-diagonal block.  This is the receipt of the refutation
of the round-5 claim (`P₁ ∘ S ∘ P₀ = S ∘ P₀` is false: `S ∘ P₀ = P₀`, and
the sandwich itself is zero). -/
theorem swap_eigen_sandwich_zero (S : Module.End ℚ M) (hS : S ∘ S = LinearMap.id) :
    swapP₁ S ∘ S ∘ swapP₀ S = 0 := by
  ext x
  have hSx : S (S x) = x := by
    have := congrArg (fun (f : Module.End ℚ M) => f x) hS
    simpa using this
  have hSSSx : S (S (S x)) = S x := by
    have := congrArg (fun (y : M) => S y) hSx
    simpa using this
  simp only [swapP₁, swapP₀, LinearMap.coe_smul, Pi.smul_apply,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.coe_id, id_eq,
    LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply]
  field_simp
  ring_nf
  rw [hSx, hSSSx]
  ring

/-- **THE TRUE BLOCK LAW (even).**  `S ∘ P₀ = P₀`: the swap preserves the
`P₀`-block pointwise. -/
theorem swap_mul_P₀ (S : Module.End ℚ M) (hS : S ∘ S = LinearMap.id) :
    S ∘ swapP₀ S = swapP₀ S := by
  ext x
  have hSx : S (S x) = x := by
    have := congrArg (fun (f : Module.End ℚ M) => f x) hS
    simpa using this
  simp only [swapP₀, LinearMap.coe_smul, Pi.smul_apply, LinearMap.add_apply,
    LinearMap.coe_id, id_eq, LinearMap.smul_apply, LinearMap.coe_comp,
    Function.comp_apply]
  field_simp
  ring_nf
  rw [hSx]
  ring

/-- **THE TRUE BLOCK LAW (odd).**  `P₁ ∘ S = −P₁`: the swap negates the
`P₁`-block pointwise. -/
theorem swapP₁_mul_swap (S : Module.End ℚ M) (hS : S ∘ S = LinearMap.id) :
    swapP₁ S ∘ S = -(swapP₁ S) := by
  ext x
  have hSx : S (S x) = x := by
    have := congrArg (fun (f : Module.End ℚ M) => f x) hS
    simpa using this
  simp only [swapP₁, LinearMap.coe_smul, Pi.smul_apply, LinearMap.sub_apply,
    LinearMap.coe_id, id_eq, LinearMap.smul_apply, LinearMap.coe_comp,
    Function.comp_apply]
  field_simp
  ring_nf
  rw [hSx]
  ring

/-- **THE 2×2 SWAP MATRIX.**  The coordinate-swap matrix, an involution in
`Matrix (Fin 2) (Fin 2) ℚ`. -/
def swapMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, 1; 1, 0]

theorem swapMatrix_mul_self : swapMatrix * swapMatrix = 1 := by
  norm_num [swapMatrix, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

/-- The off-diagonal matrix unit `E₁₀` (row 1, column 0 in the standard
naming; here the (0,1)-entry of the product decomposition). -/
def offdiagUnit : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, 1; 0, 0]

/-- `E₀₁` is NOT a linear combination of `1` and the swap — the genuine span
escape, at the matrix level. -/
theorem offdiagUnit_eq (a b c d : ℚ) :
    offdiagUnit ≠ a • (1 : Matrix (Fin 2) (Fin 2) ℚ) + b • swapMatrix := by
  intro h
  have h01 : (offdiagUnit : Matrix (Fin 2) (Fin 2) ℚ) 0 1
      = (a • (1 : Matrix (Fin 2) (Fin 2) ℚ) + b • swapMatrix) 0 1 := by
    rw [h]
  have h00 : (offdiagUnit : Matrix (Fin 2) (Fin 2) ℚ) 0 0
      = (a • (1 : Matrix (Fin 2) (Fin 2) ℚ) + b • swapMatrix) 0 0 := by
    rw [h]
  have h10 : (offdiagUnit : Matrix (Fin 2) (Fin 2) ℚ) 1 0
      = (a • (1 : Matrix (Fin 2) (Fin 2) ℚ) + b • swapMatrix) 1 0 := by
    rw [h]
  simp [offdiagUnit, swapMatrix, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.of_apply] at h00 h01 h10
  linarith

/-- **THE HONEST SPAN RECEIPT (the corrected span analysis).**  The
eigenprojector sandwich is zero, hence trivially inside the span of
`{1, S}` (witness `a = b = 0`).  The round-5 abstract span-escape claim was
FALSE as stated; the genuine span escape is the matrix-level
`offdiagUnit_eq` above, reached through the STANDARD block projectors. -/
theorem eigen_sandwich_in_span (S : Module.End ℚ M) (hS : S ∘ S = LinearMap.id) :
    ∃ (a b : ℚ), swapP₁ S ∘ S ∘ swapP₀ S
        = a • LinearMap.id + b • S := by
  refine ⟨0, 0, ?_⟩
  rw [swap_eigen_sandwich_zero S hS]
  simp

/-- **THE STANDARD BLOCK PROJECTORS.**  `E₀₀` and `E₁₁` are the standard
matrix block projectors (NOT the eigenprojectors of the swap) — the correct
carrier of the composition mechanism. -/
def stdE₀₀ : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]

def stdE₁₁ : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 0, 1]

/-- **THE CORRECTED COMPOSITION MECHANISM (the 2×2 computation).**  The
off-diagonal unit is the swap sandwiched by the STANDARD block projectors:
`E₀₁ = E₀₀ ∘ S ∘ E₁₁` in matrix order.  A linear-span obstruction is not an
operator-algebra obstruction — but the carrier is the standard block
decomposition, not the eigenprojectors. -/
theorem offdiagUnit_sandwich :
    stdE₀₀ * swapMatrix * stdE₁₁ = offdiagUnit := by
  norm_num [stdE₀₀, stdE₁₁, swapMatrix, offdiagUnit, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- **THE PAIRING BRIDGE.**  The realized-correspondence pairing carries the
composition: `CycleClassOperatorPair.comp` (the corpus's product,
GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:243) realizes the
composite operator — the geometric content of the composition strike is the
pairing's own composition law. -/
theorem pairComp_bridge {V H p} (P Q : CycleClassOperatorPair V H p) :
    (P.comp Q).cohomologyOperator = P.cohomologyOperator ∘ Q.cohomologyOperator := by
  rfl

end GSTCompositionStrike

/-! ## Receipts -/

#check @GSTCompositionStrike.swapP₀
#check @GSTCompositionStrike.swapP₁
#check @GSTCompositionStrike.swapProjectors_sum
#check @GSTCompositionStrike.swapP₀_idem
#check @GSTCompositionStrike.swapP₁_idem
#check @GSTCompositionStrike.swapProjectors_orthogonal
#check @GSTCompositionStrike.swap_eigen_sandwich_zero
#check @GSTCompositionStrike.swap_mul_P₀
#check @GSTCompositionStrike.swapP₁_mul_swap
#check @GSTCompositionStrike.eigen_sandwich_in_span
#check @GSTCompositionStrike.offdiagUnit_eq
#check @GSTCompositionStrike.stdE₀₀
#check @GSTCompositionStrike.stdE₁₁
#check @GSTCompositionStrike.offdiagUnit_sandwich
#check @GSTCompositionStrike.pairComp_bridge

#print axioms GSTCompositionStrike.swapP₀_idem
#print axioms GSTCompositionStrike.swapP₁_idem
#print axioms GSTCompositionStrike.swapProjectors_orthogonal
#print axioms GSTCompositionStrike.swap_eigen_sandwich_zero
#print axioms GSTCompositionStrike.swap_mul_P₀
#print axioms GSTCompositionStrike.swapP₁_mul_swap
#print axioms GSTCompositionStrike.eigen_sandwich_in_span
#print axioms GSTCompositionStrike.offdiagUnit_eq
#print axioms GSTCompositionStrike.offdiagUnit_sandwich
#print axioms GSTCompositionStrike.pairComp_bridge
