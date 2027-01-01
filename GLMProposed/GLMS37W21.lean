import Mathlib

/-!
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W21)

# Rank-one realization from a source and a probe — the law and its exact debt

Abstract content of the owner's finite-left strict-word compiler
(`research/proof-assembly/universal-strict-converse.md` §§1–4; its Lean part is the
purely algebraic `GSTStrictCollisionRecursion.lean`).  A strict letter is realised as
the rank-one operator `W := θ.smulRight v` of a probe functional `θ` and a source vector
`v` — the shape of the owner's `quadricFoldOperatorOf`
(GSTQuadricRulingLetterSupply.lean:139-140).

Both inputs are SUPPLIED.  Nothing below produces a source or a probe.
-/

namespace GLMS37W21

variable {F : Type*} [AddCommGroup F] [Module ℚ F]

/-- (a) **The rank-one law.** `W` reads every vector `u` through the probe and writes the
source: `W u = θ u • v`.  A detected native output `u` (`θ u ≠ 0`) is therefore transported
to a nonzero multiple of the source `v`. -/
theorem rank_one_realizes (θ : F →ₗ[ℚ] ℚ) (v u : F) :
    LinearMap.smulRight θ v u = θ u • v :=
  LinearMap.smulRight_apply θ v u

/-- The same law with `W` viewed as a `Module.End` (the form in which words `W ^ n` are
taken). -/
theorem rank_one_realizes' (θ : F →ₗ[ℚ] ℚ) (v u : F) :
    (LinearMap.smulRight θ v : Module.End ℚ F) u = θ u • v :=
  rank_one_realizes θ v u

/-- A detected output is a nonzero multiple of a nonzero source. -/
theorem rank_one_detects (θ : F →ₗ[ℚ] ℚ) (v u : F) (hv : v ≠ 0) (hθ : θ u ≠ 0) :
    (LinearMap.smulRight θ v : Module.End ℚ F) u ≠ 0 := by
  rw [rank_one_realizes']
  exact smul_ne_zero hθ hv

/-- (b) A zero source realises only the zero word. -/
theorem rank_one_needs_nonzero_source (θ : F →ₗ[ℚ] ℚ) (v : F) (hv : v = 0) :
    LinearMap.smulRight θ v = 0 := by
  subst hv
  ext u
  simp only [LinearMap.smulRight_apply, smul_zero, LinearMap.zero_apply]

/-- (b) A zero probe realises only the zero word.  The realization is vacuous unless BOTH
supplied inputs are nonzero: the source `v` and the reading `θ`. -/
theorem rank_one_needs_nonzero_probe (θ : F →ₗ[ℚ] ℚ) (v : F) (hθ : θ = 0) :
    LinearMap.smulRight θ v = 0 := by
  subst hθ
  ext u
  simp only [LinearMap.smulRight_apply, LinearMap.zero_apply, zero_smul]

/-- (c) `W` acts on multiples of the source by scaling: `W (c • v) = (c * θ v) • v`. -/
theorem rank_one_smul_source (θ : F →ₗ[ℚ] ℚ) (v : F) (c : ℚ) :
    (LinearMap.smulRight θ v : Module.End ℚ F) (c • v) = (c * θ v) • v := by
  simp only [LinearMap.smulRight_apply, LinearMap.map_smul, smul_smul]

/-- (c) The second iterate: `W (W z) = (θ z * θ v) • v` (i.e. `θ z • θ v • v`). -/
theorem rank_one_sq_apply (θ : F →ₗ[ℚ] ℚ) (v z : F) :
    (LinearMap.smulRight θ v : Module.End ℚ F)
        ((LinearMap.smulRight θ v : Module.End ℚ F) z) = (θ z * θ v) • v := by
  simp only [LinearMap.smulRight_apply, LinearMap.map_smul, smul_smul]

/-- (c) Every positive power of the word lands on the line of the source. -/
theorem rank_one_pow_apply (θ : F →ₗ[ℚ] ℚ) (v z : F) (n : ℕ) :
    ((LinearMap.smulRight θ v : Module.End ℚ F) ^ (n + 1)) z = (θ z * θ v ^ n) • v := by
  induction n with
  | zero => simp only [Nat.zero_add, pow_one, pow_zero, mul_one, LinearMap.smulRight_apply]
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    simp only [LinearMap.smulRight_apply, LinearMap.map_smul, smul_smul, pow_succ, mul_assoc]

/-- (c) **The orbit bound.** The Krylov orbit of `W` from any seed `z` lies in
`span ℚ {z, v}`.  No hypothesis on `θ v` is needed for this containment; `θ v ≠ 0` only
matters when one asks that the span be exactly two-dimensional. -/
theorem rank_one_orbit_le (θ : F →ₗ[ℚ] ℚ) (v z : F) (n : ℕ) :
    ((LinearMap.smulRight θ v : Module.End ℚ F) ^ n) z ∈ Submodule.span ℚ ({z, v} : Set F) := by
  cases n with
  | zero =>
    simp only [pow_zero, Module.End.one_apply]
    exact Submodule.subset_span (by simp)
  | succ n =>
    rw [rank_one_pow_apply]
    refine Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (by simp)

/-- Hence the Krylov span of a rank-one word has rank at most two: a rank-one word is cyclic
only on spans of rank ≤ 2.  Self-contained reproof of the CI-green
`GLMSingleWord.smulRight_span_le` (no repo import). -/
theorem rank_one_span_le (θ : F →ₗ[ℚ] ℚ) (v z : F) :
    Submodule.span ℚ
        (Set.range (fun n => ((LinearMap.smulRight θ v : Module.End ℚ F) ^ n) z)) ≤
      Submodule.span ℚ ({z, v} : Set F) :=
  Submodule.span_le.2 (Set.range_subset_iff.2 (fun n => rank_one_orbit_le θ v z n))

/-- (d) **REALIZATION DEBT.** The finite-left compiler converts a source `v ≠ 0` and a
probe `θ` with `θ v ≠ 0` into the rank-one word `W = θ ⊗ v`; the word is nonzero on the
source and its output is read by the probe.  The compiler produces NEITHER the source NOR
the probe: both are hypotheses here, exactly as in `universal-strict-converse.md` §3
("an algebraic complementary probe and an algebraic source") and §4 (`A_p = W_p`).  A
source is a genuine codimension-`p` cycle on the ORIGINAL `V.X` whose Hodge class is
nonzero — this is the Hodge-strength input, not an output of the compiler. -/
theorem realization_debt (θ : F →ₗ[ℚ] ℚ) (v : F) (hv : v ≠ 0) (hθv : θ v ≠ 0) :
    (LinearMap.smulRight θ v : Module.End ℚ F) v ≠ 0 ∧
      θ ((LinearMap.smulRight θ v : Module.End ℚ F) v) ≠ 0 := by
  constructor
  · rw [rank_one_realizes']
    exact smul_ne_zero hθv hv
  · rw [rank_one_realizes', LinearMap.map_smul]
    exact smul_ne_zero hθv hθv

#print axioms rank_one_realizes
#print axioms rank_one_realizes'
#print axioms rank_one_detects
#print axioms rank_one_needs_nonzero_source
#print axioms rank_one_needs_nonzero_probe
#print axioms rank_one_smul_source
#print axioms rank_one_sq_apply
#print axioms rank_one_pow_apply
#print axioms rank_one_orbit_le
#print axioms rank_one_span_le
#print axioms realization_debt

end GLMS37W21
