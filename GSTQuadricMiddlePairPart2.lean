import Mathlib
import GSTQuadricAnalytification
import GSTNonzeroCohomologyOfHomology
import GSTSingularCohomologyMaps
import GSTQuadricMiddlePair
import GSTQuadricHodgeData

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# WAVE3-ML3 PART 2 — THE MIDDLE PAIR (the wrapped classes + the independence)

THE TARGET (the `(α β hαβ)` plug-in gates of `quadric_world_hodge_closure`,
`GSTQuadricHodgeData.lean:977-979`, the capstone
`quadric_world_hodge_closure_of_gates`'s `α β hαβ` binders): two middle classes
of the honest cone-quotient space with their `ℚ`-linear independence, reduced
to the honest middle homology pair (ML-3 part 1's named gate
`QuadricMiddleHomology m`).

THE ROUTE (the map of ML-3 part 1's header, executed):

* §1 the reading-linearity gate — the evaluation of a cochain element at a
  fixed cycle is `ℚ`-linear in the cochain (the `ModuleCat` Hom-module laws
  at the linear-Yoneda dual's own carriers: the pair-independence's ONE
  honest linear-algebra input — ML-2 dodged it, single-class nonvanishing
  reads one element only);
* §2 the wrapped pair — the ML-2 pattern verbatim, doubled: the two
  separators of part 1 (`φA` reads `1` on `zA`, `0` on `zB`; `φB` the
  mirror) wrapped into genuine degree-`2m` cohomology classes through
  `wrapCochain`, the cocycle laws, and the `dualHomologyIso` quotient
  presentation;
* §3 the independence assembly — a relation `g 0 • α₀ + g 1 • β₀ = 0`
  pushed through the linear homology iso, reassembled as ONE quotient image
  (the `Submodule.mkQ` linearity `map_add`/`map_smul`), pulled back along
  `moduleCatToCycles`: a coboundary reads `0` on every cycle (the `dual_eval`
  + cycle law — ML-2's own `hzero''` pattern), while the separator readings
  isolate both coefficients — both die, `Fintype.linearIndependent_iff`
  closes the pair.

HONESTY LEDGER.  The honest input is exactly the named gate
`QuadricMiddleHomology m` (part 1).  No `sorry`, no new axioms, no
`native_decide`.  The GitHub CI lane `gst-quadric-middle-pair-part2.yml`
owns the kernel check.
-/

set_option maxHeartbeats 70000000
set_option maxRecDepth 20000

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
open GSTQuadricMiddlePair

namespace GSTQuadricMiddlePairPart2

/-! ## §1 The reading-linearity gate (the Hom-module laws at the dual carriers) -/

/-- **THE READING-ADD LAW** — the evaluation at a fixed cycle is additive in
the cochain: the `ModuleCat` Hom-module addition on the linear-Yoneda dual's
own carrier is pointwise. -/
private theorem cochain_add_apply {M N : ModuleCat ℚ} (f g : M ⟶ N) (x : M) :
    ModuleCat.Hom.hom (f + g) x =
      ModuleCat.Hom.hom f x + ModuleCat.Hom.hom g x := by
  first
  | exact ModuleCat.add_apply f g x
  | simp only [ModuleCat.add_apply]
  | rfl

/-- **THE READING-SMUL LAW** — the evaluation at a fixed cycle is homogeneous
in the cochain: the `ModuleCat` Hom-module scaling on the linear-Yoneda
dual's own carrier is pointwise. -/
private theorem cochain_smul_apply (c : ℚ) {M N : ModuleCat ℚ} (f : M ⟶ N)
    (x : M) :
    ModuleCat.Hom.hom (c • f) x = c • ModuleCat.Hom.hom f x := by
  first
  | exact ModuleCat.smul_apply c f x
  | simp only [ModuleCat.smul_apply]
  | rfl

/-! ## §2 The wrapped pair (the ML-2 pattern, doubled) -/

/-- **THE MIDDLE PAIR OF THE HONEST SPACE.**  From the named homology gate
(part 1), the two wrapped classes at the honest cone-quotient space, with
their `ℚ`-linear independence. -/
theorem quadricMiddlePair_of_middleHomology (m : ℕ) [NeZero m]
    (hM : QuadricMiddleHomology m) :
    ∃ α β : singularCohomologyOf (quadricSpace m) (2 * m),
      LinearIndependent ℚ ![α, β] := by
  obtain ⟨zA, zB, hzA, hzB, hpair⟩ := hM
  -- the separators (part 1's green engine)
  obtain ⟨φA, hφA_bd, hφAzA, hφAzB⟩ := quadricMiddle_separatorA m hpair
  obtain ⟨φB, hφB_bd, hφBzB, hφBzA⟩ := quadricMiddle_separatorB m hpair
  have hm : 0 < m := Nat.pos_of_neZero m
  have hn : 1 ≤ 2 * m := by omega
  -- the cocycle vanishings, read at the cochain shape's own incoming index
  -- (ML-2's `hvan0 → hvan` bridge, lines 254-265)
  have hvanA : ∀ w : (singularChainsOf (quadricSpace m)).X
      ((ComplexShape.up ℕ).next (2 * m)),
      φA (ModuleCat.Hom.hom
        ((singularChainsOf (quadricSpace m)).d
          ((ComplexShape.up ℕ).next (2 * m)) (2 * m)) w) = 0 := by
    rw [upNext_eq_downPrev (2 * m) hn,
      ← sc_f (quadricSpace m) (2 * m) hn]
    exact hφA_bd
  have hvanB : ∀ w : (singularChainsOf (quadricSpace m)).X
      ((ComplexShape.up ℕ).next (2 * m)),
      φB (ModuleCat.Hom.hom
        ((singularChainsOf (quadricSpace m)).d
          ((ComplexShape.up ℕ).next (2 * m)) (2 * m)) w) = 0 := by
    rw [upNext_eq_downPrev (2 * m) hn,
      ← sc_f (quadricSpace m) (2 * m) hn]
    exact hφB_bd
  -- the kernel memberships (both wrapped separators are cocycles)
  have hmemA : wrapCochain (quadricSpace m) (2 * m) φA ∈
      LinearMap.ker (ModuleCat.Hom.hom
        (dualShortComplex (quadricSpace m) (2 * m)).g) := by
    have h1 : ModuleCat.Hom.hom
        (dualShortComplex (quadricSpace m) (2 * m)).g
        (wrapCochain (quadricSpace m) (2 * m) φA) = 0 := by
      rw [dualSc_g (quadricSpace m) (2 * m) hn]
      exact wrapCochain_cocycle (quadricSpace m) (2 * m) φA hvanA
    exact LinearMap.mem_ker.mp h1
  have hmemB : wrapCochain (quadricSpace m) (2 * m) φB ∈
      LinearMap.ker (ModuleCat.Hom.hom
        (dualShortComplex (quadricSpace m) (2 * m)).g) := by
    have h1 : ModuleCat.Hom.hom
        (dualShortComplex (quadricSpace m) (2 * m)).g
        (wrapCochain (quadricSpace m) (2 * m) φB) = 0 := by
      rw [dualSc_g (quadricSpace m) (2 * m) hn]
      exact wrapCochain_cocycle (quadricSpace m) (2 * m) φB hvanB
    exact LinearMap.mem_ker.mp h1
  -- the two classes through the quotient presentation
  refine ⟨(dualHomologyIso (quadricSpace m) (2 * m)).inv.hom
      (Submodule.mkQ
        (LinearMap.range
          (dualShortComplex (quadricSpace m) (2 * m)).moduleCatToCycles)
        ⟨wrapCochain (quadricSpace m) (2 * m) φA, hmemA⟩),
    (dualHomologyIso (quadricSpace m) (2 * m)).inv.hom
      (Submodule.mkQ
        (LinearMap.range
          (dualShortComplex (quadricSpace m) (2 * m)).moduleCatToCycles)
        ⟨wrapCochain (quadricSpace m) (2 * m) φB, hmemB⟩), ?_⟩
  -- §3 the independence assembly
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg2 : g 0 • (dualHomologyIso (quadricSpace m) (2 * m)).inv.hom
        (Submodule.mkQ
          (LinearMap.range
            (dualShortComplex (quadricSpace m) (2 * m)).moduleCatToCycles)
          ⟨wrapCochain (quadricSpace m) (2 * m) φA, hmemA⟩) +
      g 1 • (dualHomologyIso (quadricSpace m) (2 * m)).inv.hom
        (Submodule.mkQ
          (LinearMap.range
            (dualShortComplex (quadricSpace m) (2 * m)).moduleCatToCycles)
          ⟨wrapCochain (quadricSpace m) (2 * m) φB, hmemB⟩) = 0 := by
    simpa [Fin.sum_univ_two] using hg
  -- the iso roundtrip (ML-2's own receipts, lines 286-293)
  have hround : ∀ Q : dualKerQuot (quadricSpace m) (2 * m),
      (dualHomologyIso (quadricSpace m) (2 * m)).hom.hom
        ((dualHomologyIso (quadricSpace m) (2 * m)).inv.hom Q) = Q := by
    intro Q
    have hcomp : (dualHomologyIso (quadricSpace m) (2 * m)).hom.hom.comp
        (dualHomologyIso (quadricSpace m) (2 * m)).inv.hom = LinearMap.id :=
      congrArg ModuleCat.Hom.hom
        (dualHomologyIso (quadricSpace m) (2 * m)).inv_hom_id
    have h := DFunLike.congr_fun hcomp Q
    have hc := LinearMap.comp_apply
      (dualHomologyIso (quadricSpace m) (2 * m)).hom.hom
      (dualHomologyIso (quadricSpace m) (2 * m)).inv.hom Q
    exact (h.symm.trans hc).symm.trans rfl
  -- the relation pushed through the linear iso: the quotient-level reading
  have hq : g 0 • (Submodule.mkQ
        (LinearMap.range
          (dualShortComplex (quadricSpace m) (2 * m)).moduleCatToCycles)
        ⟨wrapCochain (quadricSpace m) (2 * m) φA, hmemA⟩) +
      g 1 • (Submodule.mkQ
        (LinearMap.range
          (dualShortComplex (quadricSpace m) (2 * m)).moduleCatToCycles)
        ⟨wrapCochain (quadricSpace m) (2 * m) φB, hmemB⟩) = 0 := by
    have h0 := congrArg
      (dualHomologyIso (quadricSpace m) (2 * m)).hom.hom hg2
    rw [LinearMap.map_zero] at h0
    have h1 : (dualHomologyIso (quadricSpace m) (2 * m)).hom.hom
        (g 0 • (dualHomologyIso (quadricSpace m) (2 * m)).inv.hom
          (Submodule.mkQ
            (LinearMap.range
              (dualShortComplex (quadricSpace m) (2 * m)).moduleCatToCycles)
            ⟨wrapCochain (quadricSpace m) (2 * m) φA, hmemA⟩) +
        g 1 • (dualHomologyIso (quadricSpace m) (2 * m)).inv.hom
          (Submodule.mkQ
            (LinearMap.range
              (dualShortComplex (quadricSpace m) (2 * m)).moduleCatToCycles)
            ⟨wrapCochain (quadricSpace m) (2 * m) φB, hmemB⟩)) =
        g 0 • (Submodule.mkQ
          (LinearMap.range
            (dualShortComplex (quadricSpace m) (2 * m)).moduleCatToCycles)
          ⟨wrapCochain (quadricSpace m) (2 * m) φA, hmemA⟩) +
        g 1 • (Submodule.mkQ
          (LinearMap.range
            (dualShortComplex (quadricSpace m) (2 * m)).moduleCatToCycles)
          ⟨wrapCochain (quadricSpace m) (2 * m) φB, hmemB⟩) := by
      rw [LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul,
        hround _, hround _]
    rw [h1] at h0
    exact h0
  -- the pullback: ONE quotient image, then the toCycles-range membership
  have hzero : (Submodule.mkQ
      (LinearMap.range
        (dualShortComplex (quadricSpace m) (2 * m)).moduleCatToCycles))
      (g 0 • (⟨wrapCochain (quadricSpace m) (2 * m) φA, hmemA⟩ :
        ↥(LinearMap.ker (ModuleCat.Hom.hom
          (dualShortComplex (quadricSpace m) (2 * m)).g))) +
      g 1 • (⟨wrapCochain (quadricSpace m) (2 * m) φB, hmemB⟩ :
        ↥(LinearMap.ker (ModuleCat.Hom.hom
          (dualShortComplex (quadricSpace m) (2 * m)).g)))) = 0 := by
    rw [← LinearMap.map_smul, ← LinearMap.map_smul, ← LinearMap.map_add]
    exact hq
  obtain ⟨ψ, hψ⟩ := LinearMap.mem_range.mp
    ((Submodule.Quotient.mk_eq_zero
      (LinearMap.range
        (dualShortComplex (quadricSpace m) (2 * m)).moduleCatToCycles)).mp
      hzero)
  -- the cochain-level relation (ML-2's `hval`/`hval'` pattern, lines 300-306)
  have hval : ModuleCat.Hom.hom
      (dualShortComplex (quadricSpace m) (2 * m)).f ψ
      = g 0 • wrapCochain (quadricSpace m) (2 * m) φA
        + g 1 • wrapCochain (quadricSpace m) (2 * m) φB :=
    congrArg Subtype.val hψ
  have hval' : ModuleCat.Hom.hom
      ((singularCochainsOf (quadricSpace m)).d
        ((ComplexShape.up ℕ).prev (2 * m)) (2 * m)) ψ
      = g 0 • wrapCochain (quadricSpace m) (2 * m) φA
        + g 1 • wrapCochain (quadricSpace m) (2 * m) φB := by
    rw [← dualSc_f (quadricSpace m) (2 * m) hn]
    exact hval
  -- the closed-cycle laws, read at the cochain shape's own outgoing index
  -- (ML-2's `hcy` pattern, lines 274-277)
  have hcyA : ModuleCat.Hom.hom
      ((singularChainsOf (quadricSpace m)).d (2 * m)
        ((ComplexShape.up ℕ).prev (2 * m))) zA = 0 := by
    rw [upPrev_eq_downNext (2 * m) hn,
      ← sc_g (quadricSpace m) (2 * m) hn]
    exact hzA
  have hcyB : ModuleCat.Hom.hom
      ((singularChainsOf (quadricSpace m)).d (2 * m)
        ((ComplexShape.up ℕ).prev (2 * m))) zB = 0 := by
    rw [upPrev_eq_downNext (2 * m) hn,
      ← sc_g (quadricSpace m) (2 * m) hn]
    exact hzB
  -- a coboundary reads 0 on every cycle (ML-2's `hzero''`, lines 309-314)
  have hL0A : ModuleCat.Hom.hom
      (g 0 • wrapCochain (quadricSpace m) (2 * m) φA
        + g 1 • wrapCochain (quadricSpace m) (2 * m) φB) zA = 0 := by
    rw [← hval']
    exact (dual_eval (quadricSpace m)
      ((ComplexShape.up ℕ).prev (2 * m)) (2 * m) ψ zA).trans (by
      rw [hcyA]
      exact map_zero _)
  have hL0B : ModuleCat.Hom.hom
      (g 0 • wrapCochain (quadricSpace m) (2 * m) φA
        + g 1 • wrapCochain (quadricSpace m) (2 * m) φB) zB = 0 := by
    rw [← hval']
    exact (dual_eval (quadricSpace m)
      ((ComplexShape.up ℕ).prev (2 * m)) (2 * m) ψ zB).trans (by
      rw [hcyB]
      exact map_zero _)
  -- the separator readings (the wrapped cochain reads as the separator)
  have hA1 : ModuleCat.Hom.hom
      (wrapCochain (quadricSpace m) (2 * m) φA) zA = 1 := by
    rw [wrapCochain_hom (quadricSpace m) (2 * m) φA]
    exact hφAzA
  have hB0 : ModuleCat.Hom.hom
      (wrapCochain (quadricSpace m) (2 * m) φB) zA = 0 := by
    rw [wrapCochain_hom (quadricSpace m) (2 * m) φB]
    exact hφBzA
  have hB1 : ModuleCat.Hom.hom
      (wrapCochain (quadricSpace m) (2 * m) φB) zB = 1 := by
    rw [wrapCochain_hom (quadricSpace m) (2 * m) φB]
    exact hφBzB
  have hA0 : ModuleCat.Hom.hom
      (wrapCochain (quadricSpace m) (2 * m) φA) zB = 0 := by
    rw [wrapCochain_hom (quadricSpace m) (2 * m) φA]
    exact hφAzB
  -- the reading-linearity assembles the readings of the combination
  have hcombA : ModuleCat.Hom.hom
      (g 0 • wrapCochain (quadricSpace m) (2 * m) φA
        + g 1 • wrapCochain (quadricSpace m) (2 * m) φB) zA
      = g 0 * ModuleCat.Hom.hom
          (wrapCochain (quadricSpace m) (2 * m) φA) zA
        + g 1 * ModuleCat.Hom.hom
          (wrapCochain (quadricSpace m) (2 * m) φB) zA := by
    rw [cochain_add_apply, cochain_smul_apply, cochain_smul_apply,
      smul_eq_mul, smul_eq_mul]
  have hcombB : ModuleCat.Hom.hom
      (g 0 • wrapCochain (quadricSpace m) (2 * m) φA
        + g 1 • wrapCochain (quadricSpace m) (2 * m) φB) zB
      = g 0 * ModuleCat.Hom.hom
          (wrapCochain (quadricSpace m) (2 * m) φA) zB
        + g 1 * ModuleCat.Hom.hom
          (wrapCochain (quadricSpace m) (2 * m) φB) zB := by
    rw [cochain_add_apply, cochain_smul_apply, cochain_smul_apply,
      smul_eq_mul, smul_eq_mul]
  -- both coefficients die
  have hg0 : g 0 = 0 := by
    have hread : g 0 * (1 : ℚ) + g 1 * 0 = 0 := by
      rw [hA1, hB0] at hcombA
      rw [hcombA] at hL0A
      exact hL0A
    simp at hread
    exact hread
  have hg1 : g 1 = 0 := by
    have hread : g 0 * (0 : ℚ) + g 1 * 1 = 0 := by
      rw [hA0, hB1] at hcombB
      rw [hcombB] at hL0B
      exact hL0B
    simp at hread
    exact hread
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-! ## §3 The gate-form corollary (the capstone's exact spelling) -/

/-- **THE MIDDLE PAIR AT THE ASSEMBLED ANALYTIFICATION** — the same two
classes, stated in the capstone's own `RationalSingularCohomology` spelling
at the gate-assembled analytification (the definitional carrier bridge: the
assembled analytification's space IS the honest cone-quotient, `rfl`, and
`singularCohomologyOf A.space n = RationalSingularCohomology A n`, `rfl`). -/
theorem quadricMiddlePair_gate (m : ℕ) [NeZero m]
    (G0 : QuadricPointsGate m)
    (hM : QuadricMiddleHomology m) :
    ∃ α β : RationalSingularCohomology
        (quadricAnalytificationOfGate m G0) (2 * m),
      LinearIndependent ℚ ![α, β] := by
  obtain ⟨α, β, h⟩ := quadricMiddlePair_of_middleHomology m hM
  exact ⟨α, β, h⟩

/-! ## Receipts -/

#check QuadricMiddleHomology
#check quadricMiddle_separatorA
#check quadricMiddle_separatorB
#check quadricMiddlePair_of_middleHomology
#check quadricMiddlePair_gate

#print axioms quadricMiddlePair_of_middleHomology
#print axioms quadricMiddlePair_gate

end GSTQuadricMiddlePairPart2

end -- noncomputable section
