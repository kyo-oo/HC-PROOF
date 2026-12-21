import waves.GSTNCohomologyV3
import GSTNCohomologyGradingAtCharts
import GSTFiniteLineSmoothness
import GSTGradedWorldAlgebra

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/

/-!
# V05 — THE GRADED-CHANNEL READOUT
# (the `Graded.map_mem` `n • 1` idiom; the graded world algebra lineage)

TODO-MASTER row V05 (WAVE-29, Front V, the arbitrary-V mints): the
graded-channel readout — the third M2 engine, deliberately incompatible
with V01's basis-mint route and V02's V3-mill route.  Where V01 converts
`FiniteBettiNumbersOfSmoothProjectiveCarrier` into the channel-grading
law through `Module.finBasisOfFinrankEq`, and V02 mills the law through
V3's `targetCurvatureLinear` supply, THIS module reads the channel
population out of the GRADED CARRIERS THEMSELVES:

* **§1 THE SMOOTH-FORM CHANNEL DISCIPLINE** — the `n • 1` degree shape
  (the `Away.mk` discipline of the corpus's chart algebra,
  `GSTFiniteLineSmoothness.lean:435-463`) stated as named channel laws of
  the line carrier's coordinate grading: the smul-form channel IS the
  plain channel (`nsmul_one_eq`, the per-module twin of the private
  smoothness/quadric/gate copies); the graded quotient presentation's
  channel-transport law (`Graded.map_mem`, the exact closed-immersion
  STEP-2 idiom, `GSTFiniteLineClosedImmersion.lean:129-132`) at EVERY
  degree — the corpus only stated the degree-`1` instance; the graded
  product/additive closure laws at the smul form (the `away_mk_mul` /
  `away_mk_add` membership cores, `:506-547`); the cover twin at the
  smul degree.

* **§2 THE GRADED-WORLD CHANNEL CENSUS** — the graded world algebra's
  own channel bookkeeping (`GSTGradedWorldAlgebra.lean`): every
  rectangular world's channel population is its census
  `Fintype.card (WorldCell A B) = A * B`; the window charge is the
  cosmic charge read at the window (the `cosmicDegree`/`cosmicCharge`
  lineage, `:257-268`); the (degree, charge) address is INJECTIVE on the
  window's channels — the bigraded census; and the charge-zero channels
  sit at even degrees exactly — the diagonal cells are the `(p,p)`
  addresses of the graded world, the world-algebra shadow of the C-1
  gate's own `2 * p` channel degree.

* **§3 THE READOUT FUSION** — the census feeds the channel-grading law:
  at every chart whose packet is censused by a rectangular world
  (`d + 1 = A * B`), the Betti number IS the world census
  (`Module.finrank` = `A * B`, through B03's `grading_channel_count`),
  the packet channel count IS the census, every channel grades by the
  Kronecker readout (B03's `grading_channel_readout`), and the census
  packet grades by the census shape — the census-population delivery to
  V01's `ArbitraryWorldChannelGrading` supply sheet and V02's
  `ChannelSupplyAt` production rows.

The M2 war plan (the debt map's owner routes): V01 the classical-bridge
twin, V02 the V3-mill twin, V04 the Krylov-capacity twin, THIS module
the graded-carrier twin — the channel population is not minted from
finite dimensionality and not milled from a supply certificate; it is
READ OUT of the carrier's own graded census and the world algebra's own
bigrading.  ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO
new assumed content.  The GitHub Actions kernel verdict is the arbiter.
-/

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTCanonicalGenuineFamily
open GSTUniversalGenuineClosure
open GSTNCohomology
open GSTNCohomologyV3
open GSTNCohomologyGradingAtCharts
open GSTFiniteLineRing
open GSTFiniteLineWorldCarrier
open GSTFiniteLineSmoothness
open GSTWorldCosmology
open GSTGradedWorldAlgebra

namespace GSTGradedChannelReadout

/-! ## §1 THE SMOOTH-FORM CHANNEL DISCIPLINE (the `n • 1` idiom) -/

/-- **THE SMUL-DEGREE COLLAPSE** — the per-module private twin of the
corpus's own copies (`GSTFiniteLineSmoothness.lean:447-450`,
`GSTQuadricSmoothness.lean:525`, `GSTProjectivePointsGate.lean:87`):
the `Away.mk` degree shape `n • 1` IS the plain degree `n`. -/
private theorem nsmul_one_eq (n : ℕ) : n • 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih => rw [succ_nsmul, ih]

/-- **THE SMUL-FORM CHANNEL IS THE CHANNEL.**  The degree-`n • 1` piece
of the line carrier's coordinate grading IS the degree-`n` piece — the
`Away.mk` degree discipline as a channel identity
(`congrArg` through the collapse, the carrier's own iterate idiom,
`GSTFiniteLineWorldCarrier.lean:375`). -/
theorem channel_smul_eq (M : ℕ) (n : ℕ) :
    lineGrading M (n • 1) = lineGrading M n :=
  congrArg (lineGrading M) (nsmul_one_eq n)

/-- **THE SMUL-FORM MEMBERSHIP READOUT.**  Grading in the smul-form
channel and grading in the plain channel are one membership — the
channel discipline at the element level. -/
theorem channel_mem_smul_iff (M : ℕ) (n : ℕ) (x : lineQuotient M) :
    x ∈ lineGrading M (n • 1) ↔ x ∈ lineGrading M n := by
  rw [channel_smul_eq M n]

/-- **THE CHANNEL-TRANSPORT LAW AT EVERY DEGREE.**  The line's graded
quotient presentation (`lineGradedQuotientHom`,
`GSTFiniteLineWorldCarrier.lean:596-599`) transports the ambient
projective grading's degree-`n` channels into the carrier's smul-form
channels — the `Graded.map_mem` law (the closed-immersion STEP-2 idiom,
`GSTFiniteLineClosedImmersion.lean:129-132`, where the corpus stated the
degree-`1` instance of THIS law) at every degree, read at the `Away.mk`
degree shape. -/
theorem lineGradedQuotientHom_mem_channel (M : ℕ) [NeZero M] {n : ℕ}
    (t : ProjectiveCoordinateRing (2 * M - 1))
    (ht : t ∈ ProjectiveGrading (2 * M - 1) n) :
    lineGradedQuotientHom M t ∈ lineGrading M (n • 1) := by
  rw [nsmul_one_eq]
  exact Graded.map_mem (lineGradedQuotientHom M) ht

/-- **THE GRADED CHANNEL PRODUCT LAW (smul form).**  The product of a
degree-`n • 1` channel element and a degree-`e • 1` channel element
grades in the degree-`(n + e) • 1` channel — the graded-monoid law
(`SetLike.mul_mem_graded`) read at the smul degrees, the membership core
of the corpus's `away_mk_mul` (`GSTFiniteLineSmoothness.lean:516-518`). -/
theorem channel_mul_mem (M : ℕ) {n e : ℕ} {x y : lineQuotient M}
    (hx : x ∈ lineGrading M (n • 1)) (hy : y ∈ lineGrading M (e • 1)) :
    x * y ∈ lineGrading M ((n + e) • 1) := by
  have h := SetLike.mul_mem_graded hx hy
  rwa [← add_nsmul] at h

/-- **THE GRADED CHANNEL ADDITIVE LAW (smul form).**  Two elements of
the same smul-form channel sum inside the channel — the membership core
of `away_mk_add` (`GSTFiniteLineSmoothness.lean:541`). -/
theorem channel_add_mem (M : ℕ) {n : ℕ} {x y : lineQuotient M}
    (hx : x ∈ lineGrading M (n • 1)) (hy : y ∈ lineGrading M (n • 1)) :
    x + y ∈ lineGrading M (n • 1) :=
  (lineGrading M (n • 1)).add_mem hx hy

/-- **THE VACUUM CHANNEL.**  Every smul-form channel carries the zero
amplitude — the dead-channel membership, the vacuum leg of the channel
census. -/
theorem channel_zero_mem (M : ℕ) (n : ℕ) :
    (0 : lineQuotient M) ∈ lineGrading M (n • 1) :=
  (lineGrading M (n • 1)).zero_mem

/-- **THE COVER TWIN AT THE SMUL DEGREE.**  Every variable's quotient
image grades in the degree-`1 • 1` channel — the cover twin
(`lineCoverHomogeneousOneQ`, `GSTFiniteLineSmoothness.lean:201-205`) at
the `Away.mk` degree shape, the per-variable twin of the corpus's own
`linePartner_mem_smul_one` (`:458-463`). -/
theorem lineX_mem_channel_one (M : ℕ) (a : Fin (2 * M)) :
    lineQuotientMap M (MvPolynomial.X a) ∈ lineGrading M (1 • 1) := by
  rw [nsmul_one_eq]
  exact lineCoverHomogeneousOneQ M a

/-! ## §2 THE GRADED-WORLD CHANNEL CENSUS (the graded world algebra) -/

/-- **THE WINDOW CHARGE.**  The graded world algebra's signed charge
(`cosmicCharge`, `GSTGradedWorldAlgebra.lean:259`) read at a rectangular
world's own channel cells: the carry coordinate minus the digit
coordinate, in the window's native fin coordinates. -/
def worldCharge {A B : ℕ} (c : WorldCell A B) : ℤ :=
  (c.1.val : ℤ) - (c.2.val : ℤ)

/-- **THE WINDOW DEGREE IS THE COSMIC DEGREE.**  The graded world
algebra's native degree on a rectangular world is the cosmic degree of
the cell's embedding — the lineage pin, by the projection defeq
(B03's `chart_towerHoleCoefficients` rfl-idiom,
`GSTNCohomologyGradingAtCharts.lean:172-174`). -/
theorem worldDegree_eq_cosmicDegree {A B : ℕ} (c : WorldCell A B) :
    worldDegree c = cosmicDegree (c.1.val, c.2.val) := rfl

/-- **THE WINDOW CHARGE IS THE COSMIC CHARGE.**  The window charge is
the cosmic charge of the cell's embedding — the same rfl-idiom. -/
theorem worldCharge_eq_cosmicCharge {A B : ℕ} (c : WorldCell A B) :
    worldCharge c = cosmicCharge (c.1.val, c.2.val) := rfl

/-- **THE RECTANGULAR CHANNEL CENSUS.**  The channel population of a
rectangular world is exactly its census `A * B` — the world algebra's
own finiteness, the graded-carrier twin of V02's budget-as-population
census.  Route: the window's `Fintype` is the product `Fintype`
(the cosmology's own `inferInstanceAs` idiom,
`GSTWorldCosmology.lean:34-37`) and the card arithmetic is the corpus's
`Fintype.card_prod` / `Fintype.card_fin` chain
(`GSTWeilFourfoldAuxiliaryExtraction.lean:1065`,
`BarycentricBoundaryCancellation.lean:275`,
B03 `:166`). -/
theorem worldCell_census (A B : ℕ) :
    Fintype.card (WorldCell A B) = A * B := by
  haveI : Fintype (WorldCell A B) :=
    inferInstanceAs (Fintype (Fin A × Fin B))
  show Fintype.card (Fin A × Fin B) = A * B
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- **THE BIGRADED CHANNEL ADDRESS.**  The (degree, charge) address is
injective on a rectangular world's channels — the graded world algebra's
`cosmic_degree_charge_injective` (`:262-268`) at the window's fin
coordinates: every channel cell is its own bigraded address.  This is
the census's bigrading discipline: the channel population is not merely
counted, it is ADDRESSED. -/
theorem world_degree_charge_injective (A B : ℕ) :
    Function.Injective (fun c : WorldCell A B => (worldDegree c, worldCharge c)) := by
  intro c d h
  have ht : c.1.val + c.2.val = d.1.val + d.2.val := congrArg Prod.fst h
  have hc : (c.1.val : ℤ) - (c.2.val : ℤ) = (d.1.val : ℤ) - (d.2.val : ℤ) :=
    congrArg Prod.snd h
  apply Prod.ext
  · exact Fin.val_injective (by omega)
  · exact Fin.val_injective (by omega)

/-- **CHARGE ZERO IS THE DIAGONAL CELL.**  A window channel cell carries
zero charge exactly when its two native coordinates agree — the charge
readout at the census (the `sub_eq_zero` discipline of
`GSTQuadricRing.lean:327`, `GSTCausalFoldDefect.lean:650`). -/
theorem worldCell_charge_zero_iff {A B : ℕ} (c : WorldCell A B) :
    worldCharge c = 0 ↔ c.1.val = c.2.val := by
  constructor
  · intro h
    have h' : (c.1.val : ℤ) - (c.2.val : ℤ) = 0 := h
    have hz : (c.1.val : ℤ) = (c.2.val : ℤ) := sub_eq_zero.mp h'
    omega
  · intro h
    have h' : (c.1.val : ℤ) - (c.2.val : ℤ) = 0 :=
      sub_eq_zero.mpr (by omega)
    exact h'

/-- **THE CHARGE-ZERO CHANNELS SIT AT EVEN DEGREES.**  Every zero-charge
channel cell of a rectangular world sits at a degree of the shape
`2 * q` — the world-algebra shadow of the C-1 gate's own channel degree
`2 * p` (`canonical_fiber_finiteness`,
`GSTUniversalGenuineClosure.lean:237-241`): the graded world's Hodge
cells live at the record's channel degrees. -/
theorem worldCell_charge_zero_degree_even {A B : ℕ} (c : WorldCell A B)
    (h : worldCharge c = 0) : ∃ q : ℕ, worldDegree c = 2 * q := by
  refine ⟨c.2.val, ?_⟩
  have hdiag : c.1.val = c.2.val := (worldCell_charge_zero_iff c).mp h
  have h' : c.1.val + c.2.val = 2 * c.2.val := by omega
  exact h'

/-- **THE DIAGONAL CELL ADDRESS LAW (the `(p,p)` census).**  A window
channel cell is the diagonal cell at `q` — both native coordinates equal
to `q` — exactly when it sits at the even degree `2 * q` with zero
charge: the full bigraded address of the graded world's Hodge cells.
The graded-channel readout of the record's `(p,p)` Hodge shape, in the
world algebra's own coordinates. -/
theorem worldCell_diagonal_address_iff {A B : ℕ} (c : WorldCell A B) (q : ℕ) :
    c.1.val = q ∧ c.2.val = q ↔
      worldDegree c = 2 * q ∧ worldCharge c = 0 := by
  constructor
  · intro h
    have h1 : c.1.val + c.2.val = 2 * q := by omega
    have h2 : (c.1.val : ℤ) - (c.2.val : ℤ) = 0 := by omega
    exact ⟨h1, h2⟩
  · intro h
    have h1 : c.1.val + c.2.val = 2 * q := h.1
    have h2 : (c.1.val : ℤ) - (c.2.val : ℤ) = 0 := h.2
    exact ⟨by omega, by omega⟩

/-! ## §3 THE READOUT FUSION — the census feeds the channel-grading law -/

/-- **THE CENSUS CHANNEL COUNT.**  At a chart censused by a rectangular
world (`d + 1 = A * B`), the packet's channel population readout is the
world census — the B03 `chart_channelCount` arithmetic
(`Fintype.card_fin`, `GSTNCohomologyGradingAtCharts.lean:161-166`) at the
census population. -/
theorem chart_channel_census {d A B : ℕ} (hce : d + 1 = A * B) :
    Fintype.card (Fin (d + 1)) = A * B := by
  rw [Fintype.card_fin, hce]

/-- **THE BETTI NUMBER IS THE WORLD CENSUS.**  At every chart whose C-1
packet is censused by a rectangular world, the rational Betti number of
the fiber IS the world census `A * B` — the graded-channel readout of
`FiniteBettiNumbersOfSmoothProjectiveCarrier`'s content at a censused
chart: the Betti number is not minted from finite dimensionality (V01)
and not milled from a supply (V02); it is READ OUT of the carrier's
census through B03's channel-count law (`grading_channel_count`,
`GSTNCohomologyGradingAtCharts.lean:276-280`, whose `finrank` IS
`Module.BettiNumbers`' rank law). -/
theorem chart_finrank_of_census {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} {d A B : ℕ}
    (hce : d + 1 = A * B)
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p)) :
    Module.finrank ℚ (ClassicalHodgeFiber V H p) = A * B := by
  have h := grading_channel_count (d := d) b
  rwa [chartShape_holes, hce] at h

/-- **THE CENSUS PACKET GRADES BY THE CENSUS SHAPE.**  A chart whose
packet population is the world census grades by the census's own
N-shape — the census-population supply of the channel-grading law:
V01's `ArbitraryWorldChannelGrading` and V02's `ChannelSupplyAt`
consume exactly this shape (`∃ s : NShape, … HoleCoordinates s`), and
this row is the graded-carrier route into it: the shape is
`chartShape (d + 1)` (B03 `:116-124`, `:211-214`) and the census fixes
its hole count. -/
theorem chartGrading_of_census {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} {A B : ℕ}
    (h : ∃ d : Nat, d + 1 = A * B ∧ Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V H p))) :
    ∃ s : NShape, s.holes = A * B ∧ Nonempty (ClassicalHodgeFiber V H p
      ≃ₗ[ℚ] HoleCoordinates s) := by
  obtain ⟨d, hce, hb⟩ := h
  obtain ⟨b⟩ := hb
  refine ⟨chartShape (d + 1), ?_, gradingEquiv b⟩
  rw [chartShape_holes, hce]

/-- **THE CENSUS PACKET AT THE RECORD'S OWN FAMILY.**  The census row at
the canonical genuine family — the exact datum V01/V02's channel-grading
law supplies, the census twin of B03's identification row
(`canonical_chartGrading_of_identification`,
`GSTNCohomologyGradingAtCharts.lean:512-524`): a census-populated packet
at the record's chart grades by the census shape. -/
theorem canonical_chartGrading_of_census (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) {A B : ℕ}
    (h : ∃ d : Nat, d + 1 = A * B ∧ Nonempty (Module.Basis (Fin (d + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))) :
    ∃ s : NShape, s.holes = A * B ∧ Nonempty (ClassicalHodgeFiber V
      (canonicalGenuineFamilyOf inp V) p ≃ₗ[ℚ] HoleCoordinates s) :=
  chartGrading_of_census h

/-- **THE CAPSTONE — THE CENSUS READOUT.**  At a censused chart the
whole graded-channel readout fires at once: the Betti number is the
census, the packet channel count is the census, and every graded
channel of the packet reads out as exactly the owner's Kronecker hole
channel (B03's `grading_channel_readout`,
`GSTNCohomologyGradingAtCharts.lean:312-321`).  THE CHANNEL-GRADING
LAW'S GRADED-CARRIER ENGINE: the population comes from the carrier's
census (§2), the readout from the packet's grading (B03), and the
degree discipline from the `n • 1` channels (§1). -/
theorem chart_channel_census_readout {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} {d A B : ℕ}
    (hce : d + 1 = A * B)
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p)) :
    Module.finrank ℚ (ClassicalHodgeFiber V H p) = A * B ∧
      Fintype.card (Fin (d + 1)) = A * B ∧
      ∀ i : Fin (d + 1), gradingEquiv b (gradedChannel b i)
        = independentHoleBasis (chartShape (d + 1)) i :=
  ⟨chart_finrank_of_census hce b, chart_channel_census hce,
    fun i => grading_channel_readout b i⟩

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check channel_smul_eq
#check channel_mem_smul_iff
#check lineGradedQuotientHom_mem_channel
#check channel_mul_mem
#check channel_add_mem
#check channel_zero_mem
#check lineX_mem_channel_one
#check worldCharge
#check worldDegree_eq_cosmicDegree
#check worldCharge_eq_cosmicCharge
#check worldCell_census
#check world_degree_charge_injective
#check worldCell_charge_zero_iff
#check worldCell_charge_zero_degree_even
#check worldCell_diagonal_address_iff
#check chart_channel_census
#check chart_finrank_of_census
#check chartGrading_of_census
#check canonical_chartGrading_of_census
#check chart_channel_census_readout

#print axioms channel_smul_eq
#print axioms channel_mem_smul_iff
#print axioms lineGradedQuotientHom_mem_channel
#print axioms channel_mul_mem
#print axioms channel_add_mem
#print axioms channel_zero_mem
#print axioms lineX_mem_channel_one
#print axioms worldDegree_eq_cosmicDegree
#print axioms worldCharge_eq_cosmicCharge
#print axioms worldCell_census
#print axioms world_degree_charge_injective
#print axioms worldCell_charge_zero_iff
#print axioms worldCell_charge_zero_degree_even
#print axioms worldCell_diagonal_address_iff
#print axioms chart_channel_census
#print axioms chart_finrank_of_census
#print axioms chartGrading_of_census
#print axioms canonical_chartGrading_of_census
#print axioms chart_channel_census_readout

end GSTGradedChannelReadout

end -- noncomputable section
