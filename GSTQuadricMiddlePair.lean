import Mathlib
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricWorld
import GSTQuadricAnalytification
import GSTNonzeroCohomologyOfHomology
import GSTSingularCohomologyMaps
import GSTQuadricClassScaffold
import GSTQuadricHodgeData

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# WAVE3-ML3 — THE MIDDLE-PAIR REDUCTION ENGINE (PART 1: THE GATE + THE SEPARATORS)

THE TARGET (the `(α β hαβ)` plug-in gates of `quadric_world_hodge_closure`,
`GSTQuadricHodgeData.lean:977-979`): the two middle classes with their
linear independence, reduced to the honest middle homology pair of the
honest cone-quotient space.

THIS FILE (part 1 of the ML-3 front — the gate and the separator pair, fully proved):

* **§1 the named gate** — `QuadricMiddleHomology m`: two degree-`2m` cycles
  `zA zB` of the honest cone-quotient space, each closed under the
  boundary, with the PAIR non-boundary law (no rational linear combination
  of the two is a boundary — the primitive rank-`2` homology input).
* **§2 the separator pair** — the green annihilator engine
  (`exists_linearFunctional_separating_submodule`,
  `GSTClassicalHodgeAtomicAnnihilator.lean:36`) applied on the BOUNDARY
  QUOTIENT (the annihilator's own internal route, doubled): `φA` separates
  the image of `zA` from the span of the image of `zB`, pulled back along
  the linear quotient map and scaled — it reads `1` on `zA`, `0` on `zB`,
  and vanishes on every boundary; `φB` the mirror.

THE SUCCESSOR CONTENT (part 2 of the front, mapped and named):

* the wrapped classes `α₀ β₀` — the ML-2 pattern verbatim, doubled
  (`wrapCochain` + `wrapCochain_cocycle` + the `dualHomologyIso` quotient
  presentation, `GSTNonzeroCohomologyOfHomology.lean:229-328`);
* the reading-linearity at a cycle — the evaluation at a fixed cycle is
  linear in the cochain (the Hom-module structure of the linear-Yoneda
  dual is pointwise — the pair-independence's one honest linear-algebra
  input; ML-2 dodged it: single-class nonvanishing reads one element only);
* the independence assembly — a relation pushed through the linear
  homology iso, reassembled as ONE quotient image (the `Submodule.mkQ`
  linearity `map_smul`/`map_add`), read at the two cycles: a coboundary
  reads `0` on every cycle (`dual_eval` + the cycle law — ML-2's own
  `hzero''` pattern), while the separator readings isolate both
  coefficients — both die, `Fintype.linearIndependent_iff` closes `hαβ`.

THE HONEST INPUT: `QuadricMiddleHomology m` — the deep rank-`2` middle
homology content of the honest quadric space — stays a NAMED GATE (the
council map's verdict: the corpus has no quadric homology engine; the
G3 front is the successor content).
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTNonzeroCohomologyOfHomology
open GSTSingularCohomologyMaps
open GSTClassicalHodgeAtomicAnnihilator
open GSTQuadricAnalytification
open GSTQuadricClassScaffold
open GSTQuadricHodgeData

namespace GSTQuadricMiddlePair

/-! ## §1 The named gate -/

/-- **THE MIDDLE-HOMOLOGY PAIR GATE** — the honest rank-`2` input at the
middle weight `2m`: two closed degree-`2m` cycles of the honest cone-quotient
space, with the pair non-boundary law (no rational linear combination of
the two lies in the boundary range — the primitive rank-`2` homology
nondegeneracy at the middle weight). -/
def QuadricMiddleHomology (m : ℕ) : Prop :=
  ∃ zA zB : (singularChainsOf (quadricSpace m)).X (2 * m),
    ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).g zA = 0 ∧
    ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).g zB = 0 ∧
    ∀ (r s : ℚ)
      (w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m))),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • zA + s • zB → r = 0 ∧ s = 0

/-! ## §2 The separator pair (the boundary-quotient route) -/

/-- **THE `A`-SEPARATOR** — a rational functional on the degree-`2m` chains
that reads `1` on `zA`, `0` on `zB`, and vanishes on every boundary.  Built
by separating the image of `zA` from the span of the image of `zB` on the
boundary quotient, then pulling back along the linear quotient map (the
annihilator engine's own internal route, doubled).  The pair law of §1 is
consumed exactly once, at `(-1, t)`. -/
theorem quadricMiddle_separatorA (m : ℕ)
    {zA zB : (singularChainsOf (quadricSpace m)).X (2 * m)}
    (hsep : ∀ (r s : ℚ)
      (w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m))),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • zA + s • zB → r = 0 ∧ s = 0) :
    ∃ φA : (singularChainsOf (quadricSpace m)).X (2 * m) →ₗ[ℚ] ℚ,
      (∀ w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m)),
        φA (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w) = 0) ∧
      φA zA = 1 ∧ φA zB = 0 := by
  -- the image of zA is not in the span of the image of zB on the boundary quotient
  have hnotmem : (Submodule.mkQ
      (LinearMap.range
        (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))) zA ∉
      Submodule.span ℚ ({(Submodule.mkQ
        (LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))) zB} :
      Set ((singularChainsOf (quadricSpace m)).X (2 * m) ⧸
        LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))) := by
    intro hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    -- t • q zB = q zA, so t • zB - zA is a boundary
    have hqdiff : (Submodule.mkQ
        (LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f)))
        (t • zB - zA) = 0 := by
      rw [LinearMap.map_sub, ← ht, LinearMap.map_smul, sub_self]
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp
      ((Submodule.Quotient.mk_eq_zero
        (LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))).mp
        hqdiff)
    -- the boundary equation: f w = t • zB - zA = (-1) • zA + t • zB
    obtain ⟨hr, _⟩ := hsep (-1) t w (by
      rw [hw, neg_one_smul]
      abel)
    exact absurd hr (by norm_num)
  -- the annihilator engine on the boundary quotient
  obtain ⟨ell, hell0, hellz⟩ := exists_linearFunctional_separating_submodule
    (Submodule.span ℚ ({(Submodule.mkQ
      (LinearMap.range
        (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))) zB} :
      Set ((singularChainsOf (quadricSpace m)).X (2 * m) ⧸
        LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))))
    ((Submodule.mkQ
      (LinearMap.range
        (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))) zA)
    hnotmem
  -- the pulled-back separator, scaled to read 1 on zA
  refine ⟨(ell ((Submodule.mkQ
      (LinearMap.range
        (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))) zA))⁻¹ •
      (ell.comp (Submodule.mkQ
        (LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f)))), ?_, ?_, ?_⟩
  · -- vanishing on boundaries: the quotient reads 0 there
    intro w
    have h0 : (Submodule.mkQ
        (LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f)))
        (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w) = 0 :=
      (Submodule.Quotient.mk_eq_zero
        (LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))).mpr
        (LinearMap.mem_range_self _ w)
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, h0, map_zero,
      smul_zero]
  · -- reads 1 on zA: the scaled separator
    have h1 : (ell ((Submodule.mkQ
        (LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))) zA))⁻¹ *
        ell ((Submodule.mkQ
        (LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))) zA) = 1 :=
      inv_mul_cancel₀ hellz
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    exact h1
  · -- reads 0 on zB: the span membership
    have hz : ell ((Submodule.mkQ
        (LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))) zB) = 0 :=
      hell0 _ (Submodule.mem_span_singleton_self _)
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, hz, map_zero,
      smul_zero]

/-- **THE `B`-SEPARATOR** — the mirror: reads `1` on `zB`, `0` on `zA`,
vanishes on every boundary.  The pair law of §1 is consumed at `(t, -1)`. -/
theorem quadricMiddle_separatorB (m : ℕ)
    {zA zB : (singularChainsOf (quadricSpace m)).X (2 * m)}
    (hsep : ∀ (r s : ℚ)
      (w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m))),
      ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w =
        r • zA + s • zB → r = 0 ∧ s = 0) :
    ∃ φB : (singularChainsOf (quadricSpace m)).X (2 * m) →ₗ[ℚ] ℚ,
      (∀ w : (singularChainsOf (quadricSpace m)).X
        ((ComplexShape.down ℕ).prev (2 * m)),
        φB (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w) = 0) ∧
      φB zB = 1 ∧ φB zA = 0 := by
  have hnotmem : (Submodule.mkQ
      (LinearMap.range
        (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))) zB ∉
      Submodule.span ℚ ({(Submodule.mkQ
        (LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))) zA} :
      Set ((singularChainsOf (quadricSpace m)).X (2 * m) ⧸
        LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))) := by
    intro hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have hqdiff : (Submodule.mkQ
        (LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f)))
        (t • zA - zB) = 0 := by
      rw [LinearMap.map_sub, ← ht, LinearMap.map_smul, sub_self]
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp
      ((Submodule.Quotient.mk_eq_zero
        (LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))).mp
        hqdiff)
    obtain ⟨_, hs⟩ := hsep t (-1) w (by
      rw [hw, neg_one_smul]
      abel)
    exact absurd hs (by norm_num)
  obtain ⟨ell, hell0, hellz⟩ := exists_linearFunctional_separating_submodule
    (Submodule.span ℚ ({(Submodule.mkQ
      (LinearMap.range
        (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))) zA} :
      Set ((singularChainsOf (quadricSpace m)).X (2 * m) ⧸
        LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))))
    ((Submodule.mkQ
      (LinearMap.range
        (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))) zB)
    hnotmem
  refine ⟨(ell ((Submodule.mkQ
      (LinearMap.range
        (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))) zB))⁻¹ •
      (ell.comp (Submodule.mkQ
        (LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f)))), ?_, ?_, ?_⟩
  · intro w
    have h0 : (Submodule.mkQ
        (LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f)))
        (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f w) = 0 :=
      (Submodule.Quotient.mk_eq_zero
        (LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))).mpr
        (LinearMap.mem_range_self _ w)
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, h0, map_zero,
      smul_zero]
  · have h1 : (ell ((Submodule.mkQ
        (LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))) zB))⁻¹ *
        ell ((Submodule.mkQ
        (LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))) zB) = 1 :=
      inv_mul_cancel₀ hellz
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    exact h1
  · have hz : ell ((Submodule.mkQ
        (LinearMap.range
          (ModuleCat.Hom.hom (chainShortComplex (quadricSpace m) (2 * m)).f))) zA) = 0 :=
      hell0 _ (Submodule.mem_span_singleton_self _)
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, hz, map_zero,
      smul_zero]

/-! ## Receipts -/

#check QuadricMiddleHomology
#check quadricMiddle_separatorA
#check quadricMiddle_separatorB

#print axioms GSTQuadricMiddlePair.quadricMiddle_separatorA
#print axioms GSTQuadricMiddlePair.quadricMiddle_separatorB

end GSTQuadricMiddlePair

end -- noncomputable section
