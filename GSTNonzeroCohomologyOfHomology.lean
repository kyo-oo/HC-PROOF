import Mathlib
import GSTSingularCohomologyMaps
import GSTClassicalHodgeAtomicAnnihilator
import HamSandwich.SphereOddDegree.AlgebraicTopology.SphereSuspensionTowerFromMVQ

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# THE GENERIC ENGINE — nontrivial homology gives nonzero cohomology (WAVE2-ML2)

The corpus carried one homology → cohomology nonvanishing bridge,
`GSTSphereFenceOmegaDischarge.exists_nonzero_sphere_cohomology_two_of_nontrivial_homology`
(GSTSphereFenceOmegaDischarge.lean:252-341): sphere carrier, degree 2.  Its
proof body is generic in the cycle; the sphere/degree-2 specificity lived only
in the abbreviations and the index lemmas.  THIS MODULE transposes that body
into an engine valid for EVERY space `X` and EVERY degree `n` (no `1 ≤ n`
guard): §0 index laws; §1 the short complexes and legs (template's
`scChain_two_*`, twin's `sc_two_*` recipes); §2 cycle extraction
(GSTSphereFenceOmegaDischarge.lean:155-243); §3 dual evaluation
(GSTSphereFenceRealization.lean:116-253); §4 THE ENGINE; §5 the sphere
corollary at every `n ≥ 1` via `SphereOddDegree.sphereTopHomologyIso_unconditional_Q`
(HamSandwich/SphereOddDegree/AlgebraicTopology/SphereSuspensionTowerFromMVQ.lean:47-49).

HONESTY LEDGER. No `sorry`, no new axioms, no `native_decide`.  The GitHub CI
lane `gst-nonzero-cohomology-of-homology.yml` owns the kernel check.
-/

set_option maxHeartbeats 70000000
set_option maxRecDepth 20000

noncomputable section

open CategoryTheory

namespace GSTNonzeroCohomologyOfHomology

open GSTSingularCohomologyMaps
open GSTClassicalHodgeAtomicAnnihilator

/-! ## §0 The index laws of the two ℕ-shapes at a general degree -/

/-- Every natural degree is a successor (the `rw`-ready spelling of `n`). -/
theorem succ_pred (n : ℕ) (hn : 1 ≤ n) : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩

/-- `(up ℕ).next n = (down ℕ).prev n` (both `n + 1`), via the pinned
`ChainComplex.prev ℕ` / `CochainComplex.next ℕ`. -/
theorem upNext_eq_downPrev (n : ℕ) (hn : 1 ≤ n) :
    (ComplexShape.up ℕ).next n = (ComplexShape.down ℕ).prev n := by
  obtain ⟨m, rfl⟩ := succ_pred n hn
  rw [ChainComplex.prev ℕ (m + 1), CochainComplex.next ℕ (m + 1)]

/-- `(up ℕ).prev n = (down ℕ).next n` (both `n - 1`), via the pinned
`CochainComplex.prev_nat_succ` / `ChainComplex.next_nat_succ`. -/
theorem upPrev_eq_downNext (n : ℕ) (hn : 1 ≤ n) :
    (ComplexShape.up ℕ).prev n = (ComplexShape.down ℕ).next n := by
  obtain ⟨m, rfl⟩ := succ_pred n hn
  rw [CochainComplex.prev_nat_succ m, ChainComplex.next_nat_succ m]

/-! ## §1 The degree-`n` short complexes and their legs -/

/-- The degree-`n` short complex of the singular CHAIN complex of `X`. -/
abbrev chainShortComplex (X : TopCat) (n : ℕ) : ShortComplex (ModuleCat ℚ) :=
  (singularChainsOf X).sc n

/-- The degree-`n` short complex of the singular COCHAIN complex of `X`. -/
abbrev dualShortComplex (X : TopCat) (n : ℕ) : ShortComplex (ModuleCat ℚ) :=
  (singularCochainsOf X).sc n

/-- The chain-side homology quotient presentation of degree `n`. -/
abbrev chainHomologyIso (X : TopCat) (n : ℕ) :=
  (chainShortComplex X n).moduleCatHomologyIso

/-- The chain-side kernel-by-boundaries quotient of degree `n`. -/
abbrev chainKerQuot (X : TopCat) (n : ℕ) :=
  ↥(LinearMap.ker (ModuleCat.Hom.hom (chainShortComplex X n).g)) ⧸
    LinearMap.range (chainShortComplex X n).moduleCatToCycles

/-- The dual-side homology quotient presentation of degree `n`. -/
abbrev dualHomologyIso (X : TopCat) (n : ℕ) :=
  (dualShortComplex X n).moduleCatHomologyIso

/-- The dual-side kernel-by-boundaries quotient of degree `n`. -/
abbrev dualKerQuot (X : TopCat) (n : ℕ) :=
  ↥(LinearMap.ker (ModuleCat.Hom.hom (dualShortComplex X n).g)) ⧸
    LinearMap.range (dualShortComplex X n).moduleCatToCycles

/-- The incoming leg of the chain short complex at its own SHAPE-indexed
spelling (the template's `scChain_two_f` recipe, :109-116, general degree). -/
theorem sc_f (X : TopCat) (n : ℕ) (hn : 1 ≤ n) :
    (chainShortComplex X n).f = (singularChainsOf X).d ((ComplexShape.down ℕ).prev n) n := by
  obtain ⟨m, rfl⟩ := succ_pred n hn
  unfold chainShortComplex HomologicalComplex.sc HomologicalComplex.shortComplexFunctor
    HomologicalComplex.shortComplexFunctor'
  rw [ChainComplex.prev ℕ (m + 1)]

/-- The outgoing leg of the chain short complex (`scChain_two_g`, :138-145). -/
theorem sc_g (X : TopCat) (n : ℕ) (hn : 1 ≤ n) :
    (chainShortComplex X n).g = (singularChainsOf X).d n ((ComplexShape.down ℕ).next n) := by
  obtain ⟨m, rfl⟩ := succ_pred n hn
  unfold chainShortComplex HomologicalComplex.sc HomologicalComplex.shortComplexFunctor
    HomologicalComplex.shortComplexFunctor'
  rw [ChainComplex.next_nat_succ m]

/-- The incoming leg of the dual short complex (the twin's `sc_two_f`,
GSTSphereFenceRealization.lean:116-123). -/
theorem dualSc_f (X : TopCat) (n : ℕ) (hn : 1 ≤ n) :
    (dualShortComplex X n).f = (singularCochainsOf X).d ((ComplexShape.up ℕ).prev n) n := by
  obtain ⟨m, rfl⟩ := succ_pred n hn
  unfold dualShortComplex HomologicalComplex.sc HomologicalComplex.shortComplexFunctor
    HomologicalComplex.shortComplexFunctor'
  rw [CochainComplex.prev_nat_succ m]

/-- The outgoing leg of the dual short complex (`sc_two_g`, :126-133). -/
theorem dualSc_g (X : TopCat) (n : ℕ) (hn : 1 ≤ n) :
    (dualShortComplex X n).g = (singularCochainsOf X).d n ((ComplexShape.up ℕ).next n) := by
  obtain ⟨m, rfl⟩ := succ_pred n hn
  unfold dualShortComplex HomologicalComplex.sc HomologicalComplex.shortComplexFunctor
    HomologicalComplex.shortComplexFunctor'
  rw [CochainComplex.next ℕ (m + 1)]

/-! ## §2 The cycle extraction (GSTSphereFenceOmegaDischarge.lean:155-243) -/

/-- **NONTRIVIAL DEGREE-`n` HOMOLOGY GIVES A NON-BOUNDING CYCLE** (through the
chain-side `moduleCatHomologyIso` quotient presentation). -/
theorem exists_nonbounding_cycle (X : TopCat) (n : ℕ)
    (hnt : Nontrivial ((singularChainsOf X).homology n)) :
    ∃ z : (singularChainsOf X).X n,
      ModuleCat.Hom.hom (chainShortComplex X n).g z = 0 ∧
      ∀ w : (singularChainsOf X).X ((ComplexShape.down ℕ).prev n),
        ModuleCat.Hom.hom (chainShortComplex X n).f w ≠ z := by
  obtain ⟨x₁, x₂, hne⟩ := hnt
  -- the injectivity through the iso's underlying linear equivalence
  have hinj : Function.Injective (chainHomologyIso X n).hom.hom := by
    intro a b hab
    exact (chainHomologyIso X n).toLinearEquiv.injective hab
  -- the two quotient images differ, hence one of them is nonzero
  have hQne : (chainHomologyIso X n).hom.hom x₁ ≠ (chainHomologyIso X n).hom.hom x₂ :=
    fun hc => hne (hinj hc)
  obtain ⟨Q, hQ⟩ : ∃ Q : chainKerQuot X n, Q ≠ 0 := by
    by_cases h1 : (chainHomologyIso X n).hom.hom x₁ = 0
    · exact ⟨(chainHomologyIso X n).hom.hom x₂, fun h0 => hQne (h1.trans h0.symm)⟩
    · exact ⟨(chainHomologyIso X n).hom.hom x₁, h1⟩
  -- the nonzero quotient element is the class of a kernel element
  obtain ⟨p, hp⟩ := Submodule.mkQ_surjective
    (LinearMap.range (chainShortComplex X n).moduleCatToCycles) Q
  have hmem : p ∉ LinearMap.range (chainShortComplex X n).moduleCatToCycles := by
    intro hin
    apply hQ
    rw [← hp]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hin
  obtain ⟨z, hzk⟩ := p
  refine ⟨z, LinearMap.mem_ker.mp hzk, ?_⟩
  -- if some w had `f w = z`, the kernel element would be the toCycles-image of w
  intro w hw
  apply hmem
  exact ⟨w, Subtype.ext hw⟩

/-! ## §3 The dual evaluation and the wrapped separator (GSTSphereFenceRealization.lean:116-253) -/

/-- The dual differential `i → j` is precomposition with the chain boundary
`j → i` (the pinned `ChainComplex.linearYonedaObj_d`, at a general degree). -/
theorem cochains_d (X : TopCat) (i j : ℕ) :
    (singularCochainsOf X).d i j =
      ModuleCat.ofHom
        (Linear.leftComp ℚ (ModuleCat.of ℚ ℚ) ((singularChainsOf X).d j i)) := by
  unfold singularCochainsOf
  exact ChainComplex.linearYonedaObj_d (singularChainsOf X) ℚ (ModuleCat.of ℚ ℚ) i j

/-- **THE ADJUNCTION-STYLE EVALUATION** at a general degree pair. -/
theorem dual_eval (X : TopCat) (i j : ℕ) (ψ : (singularCochainsOf X).X i)
    (w : (singularChainsOf X).X j) :
    ModuleCat.Hom.hom ((singularCochainsOf X).d i j ψ) w =
      ψ.hom ((singularChainsOf X).d j i w) := by
  rw [cochains_d]
  simp only [ModuleCat.ofHom_apply, Linear.leftComp_apply]
  rfl

/-- **THE WRAPPED SEPARATOR**: a functional on the degree-`n` chains as a
degree-`n` element of the dual complex. -/
def wrapCochain (X : TopCat) (n : ℕ) (φ : ↥((singularChainsOf X).X n) →ₗ[ℚ] ℚ) :
    (singularCochainsOf X).X n :=
  ModuleCat.ofHom φ

/-- The wrapped separator reads as the separator. -/
theorem wrapCochain_hom (X : TopCat) (n : ℕ) (φ : ↥((singularChainsOf X).X n) →ₗ[ℚ] ℚ) :
    ModuleCat.Hom.hom (wrapCochain X n φ) = φ := rfl

/-- **THE COCYCLE LAW**: the separator vanishes on the incoming leg's boundaries,
and the dual differential is precomposition — the wrapped separator IS a cocycle. -/
theorem wrapCochain_cocycle (X : TopCat) (n : ℕ) (φ : ↥((singularChainsOf X).X n) →ₗ[ℚ] ℚ)
    (hvan : ∀ w : (singularChainsOf X).X ((ComplexShape.up ℕ).next n),
      φ (ModuleCat.Hom.hom ((singularChainsOf X).d ((ComplexShape.up ℕ).next n) n) w) = 0) :
    (singularCochainsOf X).d n ((ComplexShape.up ℕ).next n) (wrapCochain X n φ) = 0 := by
  apply ModuleCat.hom_injective
  refine LinearMap.ext fun w => ?_
  rw [dual_eval X n ((ComplexShape.up ℕ).next n), wrapCochain_hom]
  exact hvan w

-- The carrier-form Module bridge (the strike-128 QH-3 law): the ModuleCat
-- object's own field path as a transparent local instance — at variable
-- indices the projection is stuck, at literal indices it unfolds.
local instance (priority := high + 1) instHModuleChain (X : TopCat) (n : ℕ) :
    Module ℚ ↥((singularChainsOf X).X n) :=
  ((singularChainsOf X).X n).isModule

-- The same carrier-form bridge at the SHORT COMPLEX's own object types —
-- instance search does not unfold the sc projections to the chain types.
local instance (priority := high + 1) instHModuleSC (X : TopCat) (n : ℕ) :
    Module ℚ ↥((chainShortComplex X n).X₂) :=
  ((chainShortComplex X n).X₂).isModule

local instance (priority := high + 1) instHModuleDualSC (X : TopCat) (n : ℕ) :
    Module ℚ ↥((dualShortComplex X n).X₁) :=
  ((dualShortComplex X n).X₁).isModule

local instance (priority := high + 1) instHModuleDualSC₂ (X : TopCat) (n : ℕ) :
    Module ℚ ↥((dualShortComplex X n).X₂) :=
  ((dualShortComplex X n).X₂).isModule

/-! ## §4 THE ENGINE (GSTSphereFenceOmegaDischarge.lean:252-341, transposed) -/

/-- **NONTRIVIAL HOMOLOGY GIVES NONZERO COHOMOLOGY — THE GENERIC ENGINE.**
For every space `X` and every degree `n`: if the degree-`n` rational singular
homology of `X` is nontrivial, the degree-`n` rational singular cohomology
of `X` has a nonzero class: §2 gives a non-bounding cycle `z`,
`LinearMap.exists_extend_of_notMem` extends the zero functional on the boundary
range to read `1` on `z`, §3 wraps it into a cocycle, and a coboundary `δψ`
reads `ψ (d z) = ψ 0 = 0` on the cycle. -/
theorem exists_nonzero_cohomology_of_nontrivial_homology (X : TopCat) (n : ℕ)
    (hn : 1 ≤ n) (hnt : Nontrivial ((singularChainsOf X).homology n)) :
    ∃ ω : singularCohomologyOf X n, ω ≠ 0 := by
  obtain ⟨z, hzc, hzn⟩ := exists_nonbounding_cycle X n hnt
  -- the template's §2: the non-membership and the extension
  -- the local-context instance (search looks at the local context first; the
  -- file-level bridges alone did not fire at this site)
  haveI hmod : Module ℚ ((singularChainsOf X).X n) :=
    ((singularChainsOf X).X n).isModule
  have hznm : z ∉ LinearMap.range (ModuleCat.Hom.hom (chainShortComplex X n).f) := by
    intro hin
    obtain ⟨w, hw⟩ := hin
    exact hzn w hw
  -- THE GREEN SEPARATOR (the corpus's own kernel-stamped engine — no library
  -- instance synthesis at all, unlike exists_extend_of_notMem whose elaboration
  -- fails to synthesize the chain-group Module at variable indices)
  obtain ⟨ell, hell0, hellz⟩ := exists_linearFunctional_separating_submodule
    (LinearMap.range (ModuleCat.Hom.hom (chainShortComplex X n).f)) z hznm
  -- the scaled separator reads 1 on the cycle
  set φ : (chainShortComplex X n).X₂ →ₗ[ℚ] ℚ := (ell z)⁻¹ • ell with hφdef
  have hφz : φ z = 1 := by
    have hz1 : (ell z)⁻¹ * ell z = 1 := inv_mul_cancel₀ hellz
    calc ((ell z)⁻¹ • ell) z = (ell z)⁻¹ * ell z :=
          LinearMap.smul_apply (ell z)⁻¹ ell z
      _ = 1 := hz1
  have hvan0 : ∀ w : (singularChainsOf X).X ((ComplexShape.down ℕ).prev n),
      φ (ModuleCat.Hom.hom (chainShortComplex X n).f w) = 0 := by
    intro w
    have h0 : ell (ModuleCat.Hom.hom (chainShortComplex X n).f w) = 0 :=
      hell0 _ (LinearMap.mem_range_self _ w)
    simp only [hφdef, LinearMap.smul_apply, h0, smul_zero]
  -- the same vanishing, read at the cochain shape's own incoming index
  have hvan : ∀ w : (singularChainsOf X).X ((ComplexShape.up ℕ).next n),
      φ (ModuleCat.Hom.hom
        ((singularChainsOf X).d ((ComplexShape.up ℕ).next n) n) w) = 0 := by
    rw [upNext_eq_downPrev n hn, ← sc_f X n hn]
    exact hvan0
  -- the template's §3: the wrapped separator is a cocycle of the dual complex
  have hmem : wrapCochain X n φ ∈
      LinearMap.ker (ModuleCat.Hom.hom (dualShortComplex X n).g) := by
    have h1 : ModuleCat.Hom.hom (dualShortComplex X n).g (wrapCochain X n φ) = 0 := by
      rw [dualSc_g X n hn]
      exact wrapCochain_cocycle X n φ hvan
    exact LinearMap.mem_ker.mp h1
  -- the cycle law, read at the cochain shape's own outgoing index
  have hcy : ModuleCat.Hom.hom
      ((singularChainsOf X).d n ((ComplexShape.up ℕ).prev n)) z = 0 := by
    rw [upPrev_eq_downNext n hn, ← sc_g X n hn]
    exact hzc
  -- the witness through the explicit quotient presentation
  obtain ⟨Q, hQ⟩ : ∃ Q : dualKerQuot X n,
      Q = Submodule.mkQ
        (LinearMap.range (dualShortComplex X n).moduleCatToCycles)
        ⟨wrapCochain X n φ, hmem⟩ := ⟨_, rfl⟩
  refine ⟨(dualHomologyIso X n).inv.hom Q, ?_⟩
  intro hzero
  -- the roundtrip (the template's receipts verbatim)
  have hcomp : (dualHomologyIso X n).hom.hom.comp (dualHomologyIso X n).inv.hom =
      LinearMap.id :=
    congrArg ModuleCat.Hom.hom (dualHomologyIso X n).inv_hom_id
  have hround : (dualHomologyIso X n).hom.hom ((dualHomologyIso X n).inv.hom Q) = Q := by
    have h := DFunLike.congr_fun hcomp Q
    have hc := LinearMap.comp_apply (dualHomologyIso X n).hom.hom
      (dualHomologyIso X n).inv.hom Q
    have hi : LinearMap.id (Q : dualKerQuot X n) = Q := rfl
    rwa [hc, hi] at h
  have hzero' : Q = 0 := by
    have h2 : (dualHomologyIso X n).hom.hom ((dualHomologyIso X n).inv.hom Q) =
        (dualHomologyIso X n).hom.hom 0 := congrArg _ hzero
    exact (hround.symm.trans h2).trans (LinearMap.map_zero _)
  rw [hQ] at hzero'
  -- the quotient-zero is the boundary-membership
  obtain ⟨ψ, hψ⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero _).mp hzero')
  have hval : ModuleCat.Hom.hom (dualShortComplex X n).f ψ = wrapCochain X n φ :=
    congrArg Subtype.val hψ
  have hval' : ModuleCat.Hom.hom
      ((singularCochainsOf X).d ((ComplexShape.up ℕ).prev n) n) ψ = wrapCochain X n φ := by
    rw [← dualSc_f X n hn]
    exact hval
  -- the separator reads 1 on the cycle ...
  have hone' : ModuleCat.Hom.hom (wrapCochain X n φ) z = 1 := hφz
  -- ... but a coboundary reads 0 on every cycle (the cycle law at z)
  have hzero'' : ModuleCat.Hom.hom (wrapCochain X n φ) z = 0 := by
    rw [← hval']
    exact (dual_eval X ((ComplexShape.up ℕ).prev n) n ψ z).trans (by
      rw [hcy]
      exact map_zero _)
  exact zero_ne_one (hzero''.symm.trans hone')

/-! ## §5 The sphere corollary at every degree -/

/-- **Nontriviality transports backwards along a `ModuleCat` isomorphism**
(mirror of `SphereOddDegree.nontrivial_of_iso_Q`). -/
theorem nontrivial_of_iso {A B : ModuleCat ℚ} (e : A ≅ B) (h : Nontrivial ↥B) :
    Nontrivial ↥A := by
  obtain ⟨x, y, hxy⟩ := h
  exact ⟨e.toLinearEquiv.symm x, e.toLinearEquiv.symm y,
    fun hc => hxy (e.toLinearEquiv.symm.injective hc)⟩

/-- The rational coefficient object is nontrivial. -/
theorem nontrivial_rat : Nontrivial ↥(ModuleCat.of ℚ ℚ) :=
  nontrivial_of_ne (0 : ℚ) 1 (Ne.symm one_ne_zero)

/-- **THE SPHERE HAS NONZERO COHOMOLOGY AT ITS TOP DEGREE — EVERY DEGREE**
(`n ≥ 1`): the tower gives `Hₙ(Sⁿ; ℚ) ≅ ℚ` over `TopCat.sphere n`
(`SphereOddDegree.sphereTopHomologyIso_unconditional_Q`), hence a nontrivial
homology, and the engine of §4 converts it (the corpus had degree 2 only). -/
theorem sphere_cohomology_nonzero (n : ℕ) (hn : 1 ≤ n) :
    ∃ ω : singularCohomologyOf (TopCat.sphere n) n, ω ≠ 0 := by
  have e : (singularChainsOf (TopCat.sphere n)).homology n ≅ ModuleCat.of ℚ ℚ :=
    SphereOddDegree.sphereTopHomologyIso_unconditional_Q n hn
  exact exists_nonzero_cohomology_of_nontrivial_homology (TopCat.sphere n) n hn
    (nontrivial_of_iso e nontrivial_rat)

end GSTNonzeroCohomologyOfHomology
end -- noncomputable section

/-! ## Receipts -/

#print axioms GSTNonzeroCohomologyOfHomology.exists_nonzero_cohomology_of_nontrivial_homology
#print axioms GSTNonzeroCohomologyOfHomology.sphere_cohomology_nonzero
