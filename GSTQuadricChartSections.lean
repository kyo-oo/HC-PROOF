import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricSmoothness
import GSTQuadricWorld
import GSTQuadricPointsGate
import GSTGeometricRealizationStage2F

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# STRIKE 129 — THE QUADRIC POINTS GATE, SLICE 3 (GATE-A: the chart sections)

THE FRONT: GATE A of `quadric_world_hodge_closure` (`GSTQuadricHodgeData.lean:972`)
— the honest analytification `A : AnalytificationData (quadricWorld m)`.  This slice
is the scheme-point-to-chart-point assembly for that analytification: the exact
transposition of the CI-green finite-line chart-section machinery to the quadric
chart ring of strikes 125/127 (`GSTQuadricSmoothness.lean`) and the chart-point
classification of slice 2 (`GSTQuadricPointsGate.lean:206-268`).

* §1 `quadChartEvalRingHom m j f` (+ the ℂ-linearity `quadChartEval_chartRingHom`);
* §2 `quadChartPointHomOf`, its section property, and
  **`quadChartPointSection m j f : ComplexPoint (quadricWorld m)`** — every
  ℂ-assignment of the free ratios is a genuine complex point of the world;
* §3 `quadChartPointSection_mem_basicOpen` (the image point lies in `D₊(q (X j))`),
  `quadChartPointSection_preimage`, `quadChartPointSection_avoids`;
* §4 `quadChartLeg` / `quadChartLeg_awayι`, `quadChartReading` + its ℂ-linearity
  `quadChartReading_mem`, `quadChartPointOfSection` (the induced chart point);
* §5 `quadChartLeg_eq_of_quadChartPointHomOf`, `quadChartReading_of_quadChartPointHomOf`,
  and **`quadChartPointSection_readback`** (the induced chart point reads back to `f`).

Every proof transposes a CI-green pattern (cited file:line at the proof).  Every
statement is proved unconditionally: no placeholders, no new axioms, no
kernel-bypassing tactics.  The GitHub CI lane owns the kernel check.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000
set_option autoImplicit false

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTQuadricRing
open GSTQuadricWorldCarrier
open GSTQuadricSmoothness
open GSTQuadricWorld
open GSTQuadricPointsGate
open GSTGeometricRealizationStage2F
open MvPolynomial

namespace GSTQuadricChartSections

/-! ## §1 The chart evaluation (the ring reading of a free-ratio assignment) -/

/-- **THE CONSTANTS BRIDGE** — slice 2's `quadChartMap_C_eq`
(`GSTQuadricPointsGate.lean:215-220`), re-derived verbatim (slice 2 keeps it private). -/
private theorem quadChartMap_C_eq (m : ℕ) (j : Fin (2 * m + 2)) (c : ℂ) :
    quadChartMap m j (MvPolynomial.C c) = quadChartRingHom m j c := by
  show MvPolynomial.aeval (fun e : quadFree m j =>
    quadChartAssign m j (e : Fin (2 * m + 2))) (MvPolynomial.C c) = _
  rw [MvPolynomial.aeval_C]
  rfl

/-- **THE EVALUATION RING HOM** — a ℂ-assignment `f` of the `2m` free ratios reads
the chart ring (slice 2's kernel-stamped composite,
`GSTQuadricPointsGate.lean:231-236`; the green `chartEvalRingHom` pattern,
`GSTFiniteLineAnalytification.lean:201-205`). -/
noncomputable def quadChartEvalRingHom (m : ℕ) (j : Fin (2 * m + 2))
    (f : quadFree m j → ℂ) :
    HomogeneousLocalization.Away (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j)) →+* ℂ :=
  (MvPolynomial.aeval f).toRingHom.comp (quadChartRetracts m j)

/-- **THE EVALUATION IS ℂ-LINEAR** — slice 2's kernel-stamped `invFun` proof
(`GSTQuadricPointsGate.lean:232-236`; the green `chartEval_chartRingHom`,
`GSTFiniteLineAnalytification.lean:212-218`). -/
theorem quadChartEval_chartRingHom (m : ℕ) (j : Fin (2 * m + 2))
    (f : quadFree m j → ℂ) (c : ℂ) :
    quadChartEvalRingHom m j f (quadChartRingHom m j c) = c := by
  show MvPolynomial.aeval f
      (quadChartRetracts m j (quadChartRingHom m j c)) = c
  rw [← quadChartMap_C_eq m j c, quadChart_retract, MvPolynomial.aeval_C]
  rfl

/-- **THE EVALUATION CHART POINT** — the evaluation at `f` is a chart point of
`D₊(q (X j))` (slice 2's `quadChartPointSpace`, `GSTQuadricPointsGate.lean:206`;
the green `chartPointSpaceEval`, `GSTFiniteLineAnalytification.lean:242-245`). -/
noncomputable def quadChartPointSpaceEval (m : ℕ) (j : Fin (2 * m + 2))
    (f : quadFree m j → ℂ) : quadChartPointSpace m j where
  val := quadChartEvalRingHom m j f
  property := fun c => quadChartEval_chartRingHom m j f c

/-- The comp-form receipt of the chart-point property (the green
`chartPointSpace_comp`, `GSTFiniteLineAnalytification.lean:250-254`). -/
theorem quadChartPointSpace_comp (m : ℕ) (j : Fin (2 * m + 2))
    (h : quadChartPointSpace m j) :
    RingHom.comp h.val (quadChartRingHom m j) = RingHom.id ℂ := by
  ext c
  exact h.2 c

/-! ## §2 The chart point-section (a chart point lifts to a complex point) -/

/-- **THE CHART POINT-HOM** — a chart point lifts to a morphism from the complex
base into the quadric world (the green `chartPointHomOf`,
`GSTFiniteLineAnalytification.lean:267-271`, verbatim at the quadric grading). -/
noncomputable def quadChartPointHomOf (m : ℕ) (j : Fin (2 * m + 2))
    (h : quadChartPointSpace m j) : complexBase ⟶ (quadricWorld m).X :=
  Spec.map (CommRingCat.ofHom h.val) ≫
    Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
      (quadCoverHomogeneousOneQ m j) zero_lt_one

/-- **THE SECTION PROPERTY** — the chart point-section is a genuine complex
point.  The green `chartPointHomOf_section` calc
(`GSTFiniteLineAnalytification.lean:283-317`) verbatim on the quadric chart
square `quadChart_awayι_comp'` (`GSTQuadricSmoothness.lean:481-496`). -/
theorem quadChartPointHomOf_section (m : ℕ) (j : Fin (2 * m + 2))
    (h : quadChartPointSpace m j) :
    quadChartPointHomOf m j h ≫ (quadricWorld m).structureMap =
      𝟙 complexBase := by
  have hchart : Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
      (quadCoverHomogeneousOneQ m j) zero_lt_one ≫
      quadricStructureMap m =
      Spec.map (CommRingCat.ofHom (quadChartRingHom m j)) := quadChart_awayι_comp' m j
  have hring : (CommRingCat.ofHom (quadChartRingHom m j)) ≫
      (CommRingCat.ofHom h.val) =
      CommRingCat.ofHom (RingHom.id ℂ) := by
    apply CommRingCat.hom_ext
    exact quadChartPointSpace_comp m j h
  show (Spec.map (CommRingCat.ofHom h.val) ≫
      Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
        (quadCoverHomogeneousOneQ m j) zero_lt_one) ≫
      quadricStructureMap m = 𝟙 complexBase
  calc (Spec.map (CommRingCat.ofHom h.val) ≫
        Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
          (quadCoverHomogeneousOneQ m j) zero_lt_one) ≫
        quadricStructureMap m
      = Spec.map (CommRingCat.ofHom h.val) ≫
          (Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
            (quadCoverHomogeneousOneQ m j) zero_lt_one ≫
            quadricStructureMap m) :=
          CategoryTheory.Category.assoc _ _ _
    _ = Spec.map (CommRingCat.ofHom h.val) ≫
          Spec.map (CommRingCat.ofHom (quadChartRingHom m j)) := by rw [hchart]
    _ = Spec.map
          ((CommRingCat.ofHom (quadChartRingHom m j)) ≫
            (CommRingCat.ofHom h.val)) :=
          (Spec.map_comp _ _).symm
    _ = Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) := by rw [hring]
    _ = 𝟙 complexBase := Spec.map_id _

/-- **THE CHART POINT-SECTION** — every ℂ-assignment of the `2m` free ratios is a
genuine complex point of the quadric world (the green `chartPoint`,
`GSTFiniteLineAnalytification.lean:321-324`, indexed by slice 2's coordinate). -/
noncomputable def quadChartPointSection (m : ℕ) (j : Fin (2 * m + 2))
    (f : quadFree m j → ℂ) : ComplexPoint (quadricWorld m) :=
  ⟨quadChartPointHomOf m j (quadChartPointSpaceEval m j f),
    quadChartPointHomOf_section m j (quadChartPointSpaceEval m j f)⟩

/-! ## §3 The section lands in its own chart -/

/-- **THE SELF-FRACTION BRIDGE** — the green `isLocElem_self`
(`GSTFiniteLinePointsGateDischargeBridges.lean:204-214`), verbatim at the quadric
grading (`val_injective`, `Away.val_mk`, `val_one`, `Localization.mk_self`). -/
private theorem quadIsLocElem_self (m : ℕ) (j : Fin (2 * m + 2)) :
    HomogeneousLocalization.Away.isLocalizationElem
      (quadCoverHomogeneousOneQ m j) (quadCoverHomogeneousOneQ m j) = 1 := by
  apply HomogeneousLocalization.val_injective (𝒜 := quadGrading m)
    (x := Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))
  simp only [HomogeneousLocalization.Away.isLocalizationElem]
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
  exact Localization.mk_self
    (⟨(quadQuotientMap m (MvPolynomial.X j)) ^ 1,
      (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩ :
      Submonoid.powers (quadQuotientMap m (MvPolynomial.X j)))

/-- **THE CRUX** — the away-extension of ANY point of the chart's affine spectrum
lies in the chart's own basic open `D₊(q (X j))`: the green
`awayι_mem_basicOpen_self` (`GSTFiniteLinePointsGateDischargeBridges.lean:229-259`)
verbatim (the pinned `Proj.awayι_preimage_basicOpen`, `pin/mathlib-51e6992/Basic.lean:301`). -/
private theorem quadAwayι_mem_basicOpen_self (m : ℕ) (j : Fin (2 * m + 2))
    (q₀ : Spec (CommRingCat.of (HomogeneousLocalization.Away (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))))) :
    (Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
      (quadCoverHomogeneousOneQ m j) zero_lt_one) q₀ ∈
      Proj.basicOpen (quadGrading m) (quadQuotientMap m (MvPolynomial.X j)) := by
  have hpre : q₀ ∈ (Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
      (quadCoverHomogeneousOneQ m j) zero_lt_one) ⁻¹ᵁ
      (Proj.basicOpen (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))) := by
    rw [show (Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
        (quadCoverHomogeneousOneQ m j) zero_lt_one) ⁻¹ᵁ
        (Proj.basicOpen (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))) =
        PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
          (quadCoverHomogeneousOneQ m j) (quadCoverHomogeneousOneQ m j)) from
      Proj.awayι_preimage_basicOpen (𝒜 := quadGrading m)
        (f := quadQuotientMap m (MvPolynomial.X j))
        (f_deg := quadCoverHomogeneousOneQ m j) (hm := zero_lt_one)
        (g_deg := quadCoverHomogeneousOneQ m j) (hm' := zero_lt_one)]
    rw [quadIsLocElem_self m j]
    have hmem : ¬(1 : HomogeneousLocalization.Away (quadGrading m)
        (quadQuotientMap m (MvPolynomial.X j))) ∈ q₀.asIdeal :=
      fun h1 => q₀.isPrime.ne_top ((Ideal.eq_top_iff_one q₀.asIdeal).mpr h1)
    exact hmem
  first
  | rw [← SetLike.mem_coe] at hpre
    simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage,
      SetLike.mem_coe] at hpre
    exact hpre
  | simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage,
      SetLike.mem_coe] at hpre
    exact hpre

/-- **THE CONSTRUCTED SECTION LANDS IN ITS CHART** — the image point of the
chart point-hom lies in the chart's own basic open (the green `chartPoint_avoids`
core, `GSTFiniteLinePointsGateDischargeBridges.lean:275-285`). -/
theorem quadChartPointHomOf_mem_basicOpen (m : ℕ) (j : Fin (2 * m + 2))
    (h : quadChartPointSpace m j) (x : complexBase) :
    quadChartPointHomOf m j h x ∈
      Proj.basicOpen (quadGrading m) (quadQuotientMap m (MvPolynomial.X j)) := by
  show (Spec.map (CommRingCat.ofHom h.val) ≫
      Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
        (quadCoverHomogeneousOneQ m j) zero_lt_one) x ∈
    Proj.basicOpen (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
  rw [Scheme.Hom.comp_apply]
  exact quadAwayι_mem_basicOpen_self m j
    ((Spec.map (CommRingCat.ofHom h.val)) x)

/-- **THE PREIMAGE LAW** — the green `complexBase_preimage_eq_top_of_mem`
(`GSTFiniteLinePointsGateCoreBasic.lean:164-174`) verbatim (the pin's
point-membership shape, `research/pin/mathlib-51e6992/Basic.lean:459-477`). -/
private theorem complexBase_preimage_eq_top_of_mem {Y : Scheme}
    (p : complexBase ⟶ Y) (U : Y.Opens)
    (h : ∀ x : complexBase, p.base x ∈ U) : p ⁻¹ᵁ U = ⊤ := by
  apply le_antisymm
  · exact le_top
  · intro x _hx
    first
    | rw [← SetLike.mem_coe]
      simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, SetLike.mem_coe]
      exact h x
    | simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, SetLike.mem_coe]
      exact h x

/-- **THE SECTION'S IMAGE POINT LIES IN THE CHART** — the image point of the
chart point-section lies in `D₊(q (X j))` (the green `chartPoint_avoids` core,
`GSTFiniteLinePointsGateDischargeBridges.lean:271-288`). -/
theorem quadChartPointSection_mem_basicOpen (m : ℕ) (j : Fin (2 * m + 2))
    (f : quadFree m j → ℂ) (x : complexBase) :
    quadricComplexPointImage m (quadChartPointSection m j f) x ∈
      Proj.basicOpen (quadGrading m) (quadQuotientMap m (MvPolynomial.X j)) :=
  quadChartPointHomOf_mem_basicOpen m j (quadChartPointSpaceEval m j f) x

/-- **THE PREIMAGE FORM** — the chart leg's hypothesis holds for every
constructed section (the one-point preimage law fed by the membership above). -/
theorem quadChartPointSection_preimage (m : ℕ) (j : Fin (2 * m + 2))
    (f : quadFree m j → ℂ) :
    (quadChartPointSection m j f).1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤ :=
  complexBase_preimage_eq_top_of_mem _ _
    (fun x => quadChartPointHomOf_mem_basicOpen m j (quadChartPointSpaceEval m j f) x)

/-- **THE SECTION AVOIDS ITS OWN CHART VARIABLE** — the image point's homogeneous
ideal never contains the chart's own variable (the pinned `Proj.mem_basicOpen` +
`HomogeneousIdeal.mem_iff`; the green `chartPoint_avoids`,
`GSTFiniteLinePointsGateDischargeBridges.lean:271-288`). -/
theorem quadChartPointSection_avoids (m : ℕ) (j : Fin (2 * m + 2))
    (f : quadFree m j → ℂ) (x : complexBase) :
    quadQuotientMap m (MvPolynomial.X j) ∉
      (quadricComplexPointImage m (quadChartPointSection m j f) x).asHomogeneousIdeal.toIdeal := by
  have hmem := quadChartPointSection_mem_basicOpen m j f x
  rw [Proj.mem_basicOpen] at hmem
  intro hcontra
  exact hmem (HomogeneousIdeal.mem_iff.mp hcontra)

/-! ## §4 The chart leg and the reading (an arbitrary section through a chart) -/

/-- **THE SECTION-INTO-OPEN** — a morphism from the one-point base whose preimage
of an open is everything factors through that open's scheme restriction: the
green `sectionInto` (`GSTFiniteLinePointsGateCoreBasic.lean:187-189`) verbatim. -/
private noncomputable def sectionInto {Y : Scheme} (p : complexBase ⟶ Y)
    (U : Y.Opens) (hpre : p ⁻¹ᵁ U = ⊤) : complexBase ⟶ U.toScheme :=
  (Scheme.topIso complexBase).inv ≫ p.resLE U ⊤ (le_of_eq hpre.symm)

/-- **THE FACTORIZATION RECEIPT** — the green `sectionInto_ι`
(`GSTFiniteLinePointsGateCoreBasic.lean:197-202`) verbatim (the pinned
`Scheme.Hom.resLE_comp_ι` and `Scheme.toIso_inv_ι`). -/
private theorem sectionInto_ι {Y : Scheme} (p : complexBase ⟶ Y)
    (U : Y.Opens) (hpre : p ⁻¹ᵁ U = ⊤) :
    sectionInto p U hpre ≫ U.ι = p := by
  rw [sectionInto, CategoryTheory.Category.assoc, Scheme.Hom.resLE_comp_ι,
    ← CategoryTheory.Category.assoc, Scheme.toIso_inv_ι]
  exact CategoryTheory.Category.id_comp p

/-- **THE CHART LEG** — a complex point of the quadric world whose image lies in
the chart territory, restricted to it and carried into the affine chart through
the pinned `Proj.basicOpenIsoSpec` (`pin/mathlib-51e6992/Basic.lean:161`): the green
`chartLeg` (`GSTFiniteLinePointsGateCoreBasic.lean:216-225`) verbatim. -/
noncomputable def quadChartLeg (m : ℕ) (j : Fin (2 * m + 2))
    (p : ComplexPoint (quadricWorld m))
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤) :
    complexBase ⟶ Spec (CommRingCat.of (HomogeneousLocalization.Away (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j)))) :=
  sectionInto p.1 (Proj.basicOpen (quadGrading m)
    (quadQuotientMap m (MvPolynomial.X j))) hpre ≫
    (Proj.basicOpenIsoSpec (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
      (quadCoverHomogeneousOneQ m j) zero_lt_one).hom

/-- **THE CHART LEG'S FACTORIZATION RECEIPT** — the leg composes with the chart's
open immersion `Proj.awayι` back to the section's underlying morphism: the green
`chartLeg_awayι` (`GSTFiniteLinePointsGateCoreBasic.lean:258-291`) verbatim (the
iso-triangle on the pure `Proj` side; the explicit term-mode `assoc` and
`Eq.trans`/`congrArg` close — no rewrite-engine surgery at the `U.toScheme` seam). -/
theorem quadChartLeg_awayι (m : ℕ) (j : Fin (2 * m + 2))
    (p : ComplexPoint (quadricWorld m))
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤) :
    quadChartLeg m j p hpre ≫
      Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
        (quadCoverHomogeneousOneQ m j) zero_lt_one = p.1 := by
  have htri : (Proj.basicOpenIsoSpec (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j)) (quadCoverHomogeneousOneQ m j)
      zero_lt_one).hom ≫
    Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
      (quadCoverHomogeneousOneQ m j) zero_lt_one =
    (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))).ι := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  have hassoc : (sectionInto p.1 (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) hpre ≫
    (Proj.basicOpenIsoSpec (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
      (quadCoverHomogeneousOneQ m j) zero_lt_one).hom) ≫
    Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
      (quadCoverHomogeneousOneQ m j) zero_lt_one =
    sectionInto p.1 (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) hpre ≫
    ((Proj.basicOpenIsoSpec (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
      (quadCoverHomogeneousOneQ m j) zero_lt_one).hom ≫
      Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
        (quadCoverHomogeneousOneQ m j) zero_lt_one) :=
    CategoryTheory.Category.assoc _ _ _
  rw [quadChartLeg, hassoc]
  exact Eq.trans
    (congrArg (fun w => sectionInto p.1 (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) hpre ≫ w) htri)
    (sectionInto_ι p.1 (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) hpre)

/-- **THE CHART READING** — the `Spec.homEquiv` ring reading of the chart leg,
binder orientation VERBATIM from the green `chartReading`
(`GSTFiniteLinePointsGateCoreBasic.lean:300-308`; `GSTFinitePointAnalytification.lean:211-214`). -/
noncomputable def quadChartReading (m : ℕ) (j : Fin (2 * m + 2))
    (p : ComplexPoint (quadricWorld m))
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤) :
    HomogeneousLocalization.Away (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j)) →+* ℂ :=
  (Spec.homEquiv (R := CommRingCat.of (HomogeneousLocalization.Away (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j)))) (S := CommRingCat.of ℂ)
    (quadChartLeg m j p hpre)).hom

/-- **THE ℂ-LINEARITY (the chart-point membership)** — the reading of a genuine
section is a chart point.  The green `chartReading_mem`
(`GSTFiniteLinePointsGateCoreBasic.lean:321-390`) verbatim: the green
`chartPointHomOf_section` calc run in REVERSE (the quadric chart square
`quadChart_awayι_comp'` in the `quadChartRingHom` spelling, the contravariant
`Spec.preimage_*` transport green at `GSTFinitePointAnalytification.lean:238-243`). -/
theorem quadChartReading_mem (m : ℕ) (j : Fin (2 * m + 2))
    (p : ComplexPoint (quadricWorld m))
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤) :
    ∀ c : ℂ, quadChartReading m j p hpre (quadChartRingHom m j c) = c := by
  intro c
  have hs : Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
      (quadCoverHomogeneousOneQ m j) zero_lt_one ≫
      quadricStructureMap m =
      Spec.map (CommRingCat.ofHom (quadChartRingHom m j)) := quadChart_awayι_comp' m j
  have h0 : 𝟙 complexBase = p.1 ≫ quadricStructureMap m :=
    show 𝟙 complexBase = p.1 ≫ quadricStructureMap m from p.2.symm
  have hsq : 𝟙 complexBase =
      quadChartLeg m j p hpre ≫ Spec.map (CommRingCat.ofHom (quadChartRingHom m j)) := by
    calc 𝟙 complexBase = p.1 ≫ quadricStructureMap m := h0
      _ = (quadChartLeg m j p hpre ≫
            Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
              (quadCoverHomogeneousOneQ m j) zero_lt_one) ≫
            quadricStructureMap m := by
          -- THE BARE SEALING REWRITE: at the quadric world the ←-transposition
          -- of `quadChartLeg_awayι` closes the step syntactically, so a trailing
          -- `rfl` finds no goals (the f10a30f kernel receipt).  The corpus's own
          -- bare-`rw`-seals twin idiom, kernel-green at f10a30f:
          -- `GSTQuadricRing.lean:314`, `GSTQuadricSeeds.lean:427`,
          -- `GSTQuadricSmoothness.lean:104`.
          rw [← quadChartLeg_awayι m j p hpre]
      _ = quadChartLeg m j p hpre ≫
            (Proj.awayι (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))
              (quadCoverHomogeneousOneQ m j) zero_lt_one ≫
              quadricStructureMap m) :=
            (CategoryTheory.Category.assoc _ _ _).symm
      _ = quadChartLeg m j p hpre ≫
            Spec.map (CommRingCat.ofHom (quadChartRingHom m j)) := by rw [hs]
  have hd : (Spec.preimage (R := CommRingCat.of (HomogeneousLocalization.Away
        (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))))
      (S := CommRingCat.of ℂ) (quadChartLeg m j p hpre)) =
      CommRingCat.ofHom (quadChartReading m j p hpre) := by
    apply CommRingCat.hom_ext
    rfl
  have hfinal : (CommRingCat.ofHom (quadChartRingHom m j)) ≫
      (CommRingCat.ofHom (quadChartReading m j p hpre)) = 𝟙 (CommRingCat.of ℂ) := by
    rw [← hd]
    calc (CommRingCat.ofHom (quadChartRingHom m j)) ≫
        (Spec.preimage (R := CommRingCat.of (HomogeneousLocalization.Away
          (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))))
          (S := CommRingCat.of ℂ) (quadChartLeg m j p hpre))
        = Spec.preimage (quadChartLeg m j p hpre ≫
            Spec.map (CommRingCat.ofHom (quadChartRingHom m j))) := by
          rw [Spec.preimage_comp, Spec.preimage_map]
      _ = Spec.preimage (𝟙 complexBase) := by rw [← hsq]
      _ = 𝟙 (CommRingCat.of ℂ) := Spec.preimage_id
  have hring : RingHom.comp (quadChartReading m j p hpre) (quadChartRingHom m j) =
      RingHom.id ℂ := by
    have h2 : RingHom.comp (quadChartReading m j p hpre) (quadChartRingHom m j) =
        ((CommRingCat.ofHom (quadChartRingHom m j)) ≫
          (CommRingCat.ofHom (quadChartReading m j p hpre))).hom := rfl
    rw [h2, hfinal]
    rfl
  have hc : (RingHom.comp (quadChartReading m j p hpre) (quadChartRingHom m j)) c =
      quadChartReading m j p hpre (quadChartRingHom m j c) := rfl
  rw [← hc, hring]
  rfl

/-- **THE INDUCED CHART POINT** — the reading of a section paired with its
ℂ-linearity (the green `⟨chartReading, chartReading_mem⟩` pairing,
`GSTFiniteLinePointsGateCoreBasic.lean:405-406`). -/
noncomputable def quadChartPointOfSection (m : ℕ) (j : Fin (2 * m + 2))
    (p : ComplexPoint (quadricWorld m))
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤) : quadChartPointSpace m j :=
  ⟨quadChartReading m j p hpre, quadChartReading_mem m j p hpre⟩

/-! ## §5 The readback (the constructed section's chart point is its own `f`) -/

/-- **THE KEY LEMMA** — the chart leg of a `quadChartPointHomOf`-built section is
the `Spec.map` of its own ring hom, by MONO-CANCELLATION on `awayι` (the pin's
`cancel_mono` idiom, `pin/mathlib-51e6992/Category_Basic.lean:327-337`): the green
`chartLeg_eq_of_chartPointHomOf`
(`GSTFiniteLinePointsGateDischargeInverseA.lean:267-278`) verbatim. -/
theorem quadChartLeg_eq_of_quadChartPointHomOf (m : ℕ) (j : Fin (2 * m + 2))
    (h : quadChartPointSpace m j)
    (hpre : (quadChartPointHomOf m j h) ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤) :
    quadChartLeg m j ⟨quadChartPointHomOf m j h, quadChartPointHomOf_section m j h⟩ hpre =
      Spec.map (CommRingCat.ofHom h.val) := by
  rw [← CategoryTheory.cancel_mono (Proj.awayι (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))
      (quadCoverHomogeneousOneQ m j) zero_lt_one),
    quadChartLeg_awayι m j ⟨quadChartPointHomOf m j h, quadChartPointHomOf_section m j h⟩
      hpre]
  rfl

/-- **THE READING OF A CONSTRUCTED CHART POINT-SECTION** — the chart reading of
the section built from a chart point IS that chart point's ring hom: the key
lemma plus the green counit `Spec.preimage_map` (`GSTFinitePointAnalytification.lean:238`)
and the `homEquiv`/`preimage` defeq: the green `chartReading_of_chartPoint`
(`GSTFiniteLinePointsGateDischargeInverseA.lean:302-317`) at the generic chart point. -/
theorem quadChartReading_of_quadChartPointHomOf (m : ℕ) (j : Fin (2 * m + 2))
    (h : quadChartPointSpace m j)
    (hpre : (quadChartPointHomOf m j h) ⁻¹ᵁ (Proj.basicOpen (quadGrading m)
      (quadQuotientMap m (MvPolynomial.X j))) = ⊤) :
    quadChartReading m j ⟨quadChartPointHomOf m j h, quadChartPointHomOf_section m j h⟩ hpre =
      h.val := by
  have h1 : (Spec.preimage (R := CommRingCat.of (HomogeneousLocalization.Away
        (quadGrading m) (quadQuotientMap m (MvPolynomial.X j))))
      (S := CommRingCat.of ℂ) (quadChartLeg m j ⟨quadChartPointHomOf m j h,
        quadChartPointHomOf_section m j h⟩ hpre)) =
      CommRingCat.ofHom (quadChartReading m j ⟨quadChartPointHomOf m j h,
        quadChartPointHomOf_section m j h⟩ hpre) := by
    apply CommRingCat.hom_ext
    rfl
  have h0 : CommRingCat.ofHom (quadChartReading m j ⟨quadChartPointHomOf m j h,
        quadChartPointHomOf_section m j h⟩ hpre) =
      CommRingCat.ofHom h.val := by
    rw [← h1, quadChartLeg_eq_of_quadChartPointHomOf m j h hpre, Spec.preimage_map]
  exact congrArg (fun e => e.hom) h0

/-- **THE READBACK** — the chart point the SCHEME section determines (the induced
chart point of `quadChartPointSection m j f`) reads back to `f` through slice 2's
`quadChartPointSpace_equiv`: `ComplexPoint → chart point → quadFree → ℂ` is the
identity on the constructed points.  The reading receipt identifies the reading
with the evaluation ring hom; slice 2's kernel-stamped `right_inv` computation
(`GSTQuadricPointsGate.lean:264-268`) closes the coordinate. -/
theorem quadChartPointSection_readback (m : ℕ) (j : Fin (2 * m + 2))
    (f : quadFree m j → ℂ) :
    quadChartPointSpace_equiv m j
      (quadChartPointOfSection m j (quadChartPointSection m j f)
        (quadChartPointSection_preimage m j f)) = f := by
  have hread : quadChartReading m j (quadChartPointSection m j f)
      (quadChartPointSection_preimage m j f) = quadChartEvalRingHom m j f :=
    quadChartReading_of_quadChartPointHomOf m j (quadChartPointSpaceEval m j f)
      (quadChartPointSection_preimage m j f)
  funext e
  show quadChartReading m j (quadChartPointSection m j f)
      (quadChartPointSection_preimage m j f) (quadChartMap m j (MvPolynomial.X e)) = f e
  rw [hread]
  show MvPolynomial.aeval f
      (quadChartRetracts m j (quadChartMap m j (MvPolynomial.X e))) = f e
  rw [quadChart_retract, MvPolynomial.aeval_X]

end GSTQuadricChartSections

/-! ## CI receipts (the kernel verdict is the arbiter) -/

#print axioms GSTQuadricChartSections.quadChartPointHomOf_section
#print axioms GSTQuadricChartSections.quadChartPointSection_preimage
#print axioms GSTQuadricChartSections.quadChartPointSection_avoids
#print axioms GSTQuadricChartSections.quadChartReading_mem
#print axioms GSTQuadricChartSections.quadChartPointSection_readback
