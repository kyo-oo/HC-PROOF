/-
Copyright 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra

/-!
# R5-W4 — THE COMPOSITION STRIKE (audit Round 5, Task 4; REPAIRED)

## The obstruction that dies

Round 4's quadric obstruction: the successor-fold supply fails inside the
LINEAR SPAN of the diagonal projectors and the swap operator
(`GSTQuadricSupplyDischarge.quadric_foldLetter_not_mem_diagSwap_span`).
The audit's counter: the GST operator ALGEBRA is closed under COMPOSITION,
and a composition route reaches the off-diagonal matrix unit, which no
linear combination of `{1, S}` reaches.  A linear-span obstruction is not
an operator-algebra obstruction.

## What is constructed (abstract operator algebra, no geometry assumed)

* `swapP₀` / `swapP₁`: from any involution `S` (`S.comp S = 1`) the two
  complementary eigenprojectors `P₀ = (1+S)/2`, `P₁ = (1−S)/2`, with
  idempotence, orthogonality, and the partition of unity.
* `swap_eigen_sandwich_zero`: the CORRECTED law — the eigenprojector
  sandwich is `(1−S)S(1+S)/4 = (S − S³)/4 = 0` for an involution: the
  eigenprojectors kill exactly the off-diagonal block.  (The round-5 claim
  `P₁ ∘ S ∘ P₀ = S ∘ P₀` was FALSE — `S ∘ P₀ = P₀` is the true law, and
  the sandwich itself vanishes.  This theorem is the receipt of that
  refutation, the abstract twin of
  `GSTQuadricCompositionSupply.eigen_sandwich_zero`.)
* `swap_mul_P₀` / `swapP₁_mul_swap`: the TRUE block laws — `S ∘ P₀ = P₀`
  and `P₁ ∘ S = −P₁`: the swap preserves the even block and negates the
  odd block.
* `eigen_sandwich_in_span`: the honest span receipt — the eigenprojector
  sandwich is zero, hence trivially inside the span of `{1, S}`
  (witness `a = b = 0`).  The round-5 abstract span-escape claim was FALSE
  as stated; the genuine span escape is the matrix-level `offdiagUnit_eq`.
* `offdiagUnit_sandwich`: the CORRECTED composition mechanism — the
  off-diagonal unit is the swap sandwiched by the STANDARD block
  projectors (`stdE₀₀ * swapMatrix * stdE₁₁`), NOT by the eigenprojectors.
  This is the matrix-level twin of
  `GSTQuadricCompositionSupply.offdiag_sandwich` at the ruling basis.
* `pairComp_bridge`: the realized-correspondence pairing carries the
  composition (`CycleClassOperatorPair.comp`, the corpus's own product) —
  the geometric realization of composed operators is the pairing's
  composition law, cited at the algebra module's :243.

## Honesty ledger

The module is abstract operator algebra: the geometric instantiation (the
quadric ruling swap as `S`, the ruling projectors as the standard block
projectors, the ruling correspondences as the realized pairs) consumes the
corpus's own realized letters and is the assembly wave's next composition.
Every statement is proved unconditionally.  No `sorry`, no new axioms, no
`native_decide`.  The proofs follow the CI-verified idiom of
`GSTQuadricCompositionSupply` (`.comp` composition, explicit
`map_smul`/`map_add` linearity haves, `show`-shaped goals, the `module`
tactic for the smul arithmetic).
-/

namespace GSTCompositionStrike

open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- **THE SWAP PROJECTORS.**  From an involution `S` on `M` (as a `ℚ`-module
endomorphism, `S.comp S = 1`), the two complementary eigenprojectors. -/
def swapP₀ (S : Module.End ℚ M) : Module.End ℚ M :=
  (2 : ℚ)⁻¹ • (LinearMap.id + S)

def swapP₁ (S : Module.End ℚ M) : Module.End ℚ M :=
  (2 : ℚ)⁻¹ • (LinearMap.id - S)

theorem two_inv_ne_zero : (2 : ℚ)⁻¹ ≠ 0 := by
  exact inv_ne_zero two_ne_zero

/-- **PARTITION OF UNITY.**  `P₀ + P₁ = 1`. -/
theorem swapProjectors_sum (S : Module.End ℚ M) :
    swapP₀ S + swapP₁ S = LinearMap.id := by
  ext x
  show (2 : ℚ)⁻¹ • (x + S x) + (2 : ℚ)⁻¹ • (x - S x) = x
  module

/-- **THE SQUARE LAW TRANSFERRED.**  `S² = 1` gives the projector products:
`P₀.comp P₀ = P₀`. -/
theorem swapP₀_idem (S : Module.End ℚ M) (hS : S.comp S = LinearMap.id) :
    (swapP₀ S).comp (swapP₀ S) = swapP₀ S := by
  ext x
  have hSx : S (S x) = x := by
    have h1 := congrArg (fun f : Module.End ℚ M => f x) hS
    simpa using h1
  have e2 : S ((2 : ℚ)⁻¹ • (x + S x)) = (2 : ℚ)⁻¹ • (S x + x) := by
    rw [LinearMap.map_smul, LinearMap.map_add, hSx]
  show (2 : ℚ)⁻¹ • ((2 : ℚ)⁻¹ • (x + S x) + S ((2 : ℚ)⁻¹ • (x + S x)))
      = (2 : ℚ)⁻¹ • (x + S x)
  rw [e2]
  module

theorem swapP₁_idem (S : Module.End ℚ M) (hS : S.comp S = LinearMap.id) :
    (swapP₁ S).comp (swapP₁ S) = swapP₁ S := by
  ext x
  have hSx : S (S x) = x := by
    have h1 := congrArg (fun f : Module.End ℚ M => f x) hS
    simpa using h1
  have e4 : S ((2 : ℚ)⁻¹ • (x - S x)) = (2 : ℚ)⁻¹ • (S x - x) := by
    rw [LinearMap.map_smul, LinearMap.map_sub, hSx]
  show (2 : ℚ)⁻¹ • ((2 : ℚ)⁻¹ • (x - S x) - S ((2 : ℚ)⁻¹ • (x - S x)))
      = (2 : ℚ)⁻¹ • (x - S x)
  rw [e4]
  module

theorem swapProjectors_orthogonal (S : Module.End ℚ M)
    (hS : S.comp S = LinearMap.id) :
    (swapP₀ S).comp (swapP₁ S) = 0 := by
  ext x
  have hSx : S (S x) = x := by
    have h1 := congrArg (fun f : Module.End ℚ M => f x) hS
    simpa using h1
  have e4 : S ((2 : ℚ)⁻¹ • (x - S x)) = (2 : ℚ)⁻¹ • (S x - x) := by
    rw [LinearMap.map_smul, LinearMap.map_sub, hSx]
  show (2 : ℚ)⁻¹ • ((2 : ℚ)⁻¹ • (x - S x) + S ((2 : ℚ)⁻¹ • (x - S x))) = (0 : M)
  rw [e4]
  module

/-- **THE CORRECTED SANDWICH LAW.**  For an involution the eigenprojector
sandwich vanishes: `(1−S)S(1+S)/4 = (S − S³)/4 = 0`.  The eigenprojectors
kill exactly the off-diagonal block.  This is the receipt of the refutation
of the round-5 claim (`P₁ ∘ S ∘ P₀ = S ∘ P₀` is false: `S ∘ P₀ = P₀`, and
the sandwich itself is zero). -/
theorem swap_eigen_sandwich_zero (S : Module.End ℚ M)
    (hS : S.comp S = LinearMap.id) :
    (swapP₁ S).comp (S.comp (swapP₀ S)) = 0 := by
  ext x
  have hSx : S (S x) = x := by
    have h1 := congrArg (fun f : Module.End ℚ M => f x) hS
    simpa using h1
  have e0 : (swapP₀ S) x = (2 : ℚ)⁻¹ • (x + S x) := rfl
  have e2 : S ((2 : ℚ)⁻¹ • (x + S x)) = (2 : ℚ)⁻¹ • (S x + x) := by
    rw [LinearMap.map_smul, LinearMap.map_add, hSx]
  have e3 : S ((2 : ℚ)⁻¹ • (S x + x)) = (2 : ℚ)⁻¹ • (x + S x) := by
    rw [LinearMap.map_smul, LinearMap.map_add, hSx]
  show (2 : ℚ)⁻¹ • (S ((swapP₀ S) x) - S (S ((swapP₀ S) x))) = (0 : M)
  rw [e0, e2, e3, add_comm (S x) x, sub_self, smul_zero]

/-- **THE TRUE BLOCK LAW (even).**  `S.comp P₀ = P₀`: the swap preserves
the `P₀`-block pointwise. -/
theorem swap_mul_P₀ (S : Module.End ℚ M) (hS : S.comp S = LinearMap.id) :
    S.comp (swapP₀ S) = swapP₀ S := by
  ext x
  have hSx : S (S x) = x := by
    have h1 := congrArg (fun f : Module.End ℚ M => f x) hS
    simpa using h1
  have e2 : S ((2 : ℚ)⁻¹ • (x + S x)) = (2 : ℚ)⁻¹ • (S x + x) := by
    rw [LinearMap.map_smul, LinearMap.map_add, hSx]
  show S ((2 : ℚ)⁻¹ • (x + S x)) = (2 : ℚ)⁻¹ • (x + S x)
  rw [e2]
  module

/-- **THE TRUE BLOCK LAW (odd).**  `P₁.comp S = −P₁`: the swap negates the
`P₁`-block pointwise. -/
theorem swapP₁_mul_swap (S : Module.End ℚ M) (hS : S.comp S = LinearMap.id) :
    (swapP₁ S).comp S = -(swapP₁ S) := by
  ext x
  have hSx : S (S x) = x := by
    have h1 := congrArg (fun f : Module.End ℚ M => f x) hS
    simpa using h1
  show (2 : ℚ)⁻¹ • (S x - S (S x)) = -((2 : ℚ)⁻¹ • (x - S x))
  rw [hSx]
  module

/-- **THE HONEST SPAN RECEIPT (the corrected span analysis).**  The
eigenprojector sandwich is zero, hence trivially inside the span of
`{1, S}` (witness `a = b = 0`).  The round-5 abstract span-escape claim was
FALSE as stated; the genuine span escape is the matrix-level
`offdiagUnit_eq` above, reached through the STANDARD block projectors. -/
theorem eigen_sandwich_in_span (S : Module.End ℚ M)
    (hS : S.comp S = LinearMap.id) :
    ∃ (a b : ℚ), (swapP₁ S).comp (S.comp (swapP₀ S))
        = a • LinearMap.id + b • S := by
  refine ⟨0, 0, ?_⟩
  rw [swap_eigen_sandwich_zero S hS]
  simp

/-! ## §2 The matrix-level computation (the genuine span escape) -/

/-- **THE 2×2 SWAP MATRIX.**  The coordinate-swap matrix, an involution in
`Matrix (Fin 2) (Fin 2) ℚ`. -/
def swapMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, 1; 1, 0]

theorem swapMatrix_mul_self : swapMatrix * swapMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [swapMatrix, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply]

/-- The off-diagonal matrix unit `E₀₁` (the (0,1)-entry unit). -/
def offdiagUnit : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, 1; 0, 0]

/-- `E₀₁` is NOT a linear combination of `1` and the swap — the genuine
span escape, at the matrix level. -/
theorem offdiagUnit_eq (a b : ℚ) :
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
    Matrix.of_apply] at h00 h01 h10
  linarith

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
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [stdE₀₀, stdE₁₁, swapMatrix, offdiagUnit, Matrix.mul_apply,
      Matrix.of_apply, Fin.sum_univ_two]

/-! ## §3 The pairing bridge -/

/-- **THE PAIRING BRIDGE.**  The realized-correspondence pairing carries the
composition: `CycleClassOperatorPair.comp` (the corpus's product,
GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:243) realizes the
composite operator — the geometric content of the composition strike is the
pairing's own composition law. -/
theorem pairComp_bridge {V H p}
    (P Q : GSTClassicalHodgeCycleOperatorNaturality.CycleClassOperatorPair V H p) :
    (GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.CycleClassOperatorPair.comp P Q).cohomologyOperator =
      P.cohomologyOperator.comp Q.cohomologyOperator := by
  rfl

end GSTCompositionStrike

/-! ## Receipts -/

#check @GSTCompositionStrike.swapP₀
#check @GSTCompositionStrike.swapP₁
#check @GSTCompositionStrike.two_inv_ne_zero
#check @GSTCompositionStrike.swapProjectors_sum
#check @GSTCompositionStrike.swapP₀_idem
#check @GSTCompositionStrike.swapP₁_idem
#check @GSTCompositionStrike.swapProjectors_orthogonal
#check @GSTCompositionStrike.swap_eigen_sandwich_zero
#check @GSTCompositionStrike.swap_mul_P₀
#check @GSTCompositionStrike.swapP₁_mul_swap
#check @GSTCompositionStrike.eigen_sandwich_in_span
#check @GSTCompositionStrike.swapMatrix
#check @GSTCompositionStrike.swapMatrix_mul_self
#check @GSTCompositionStrike.offdiagUnit
#check @GSTCompositionStrike.offdiagUnit_eq
#check @GSTCompositionStrike.stdE₀₀
#check @GSTCompositionStrike.stdE₁₁
#check @GSTCompositionStrike.offdiagUnit_sandwich
#check @GSTCompositionStrike.pairComp_bridge

#print axioms GSTCompositionStrike.swapProjectors_sum
#print axioms GSTCompositionStrike.swapP₀_idem
#print axioms GSTCompositionStrike.swapP₁_idem
#print axioms GSTCompositionStrike.swapProjectors_orthogonal
#print axioms GSTCompositionStrike.swap_eigen_sandwich_zero
#print axioms GSTCompositionStrike.swap_mul_P₀
#print axioms GSTCompositionStrike.swapP₁_mul_swap
#print axioms GSTCompositionStrike.eigen_sandwich_in_span
#print axioms GSTCompositionStrike.swapMatrix_mul_self
#print axioms GSTCompositionStrike.offdiagUnit_eq
#print axioms GSTCompositionStrike.offdiagUnit_sandwich
#print axioms GSTCompositionStrike.pairComp_bridge
