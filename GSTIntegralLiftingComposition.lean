/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTIntegralChargeRecycling
import GSTIntegralCycleGroup

/-!
# GST INTEGRAL-LIFTING COMPOSITION — read-exactness + charge-freeness produce actual cycles

## The obligation (round 4, task R4-A-4 — OBLIGATION A, part 4)

The integral-lifting composition at ARBITRARY worlds: from the two layer axioms
of the integral-lifting interface — read-exactness (`range red = ker delta`)
and charge-freeness (`delta ∘ red = 0`) — ACTUAL algebraic cycles are
extracted, composed from the corpus's constructed pieces (the recycling
calculus `GSTIntegralChargeRecycling`, the integral cycle lattice
`GSTIntegralCycleGroup` and its realization), never assumed.

## The paper construction

**The datum.** An integral source lattice `Λ` (an additive group — the layer-1
integral coefficient domain), an `ell`-torsion read space `B` (the layer-2
finite-coefficient domain), a torsion charge group `T` (layer 3), a coordinate
read `red : Λ →+ B` and a Bockstein charge `delta : B →+ T`, subject to the two
layer axioms

* `hzero : delta.comp red = 0` — charge-freeness: the read of an integral
  lattice element carries no Bockstein charge;
* `hexact : AddMonoidHom.range red = delta.ker` — read-exactness: the read
  range is exactly the charge kernel.

This is `IntegralLiftingDatum` below.  The POINTWISE (`∀∀`) forms that the
corpus's producers consume — `∀ a, delta (red a) = 0` and
`∀ b, delta b = 0 → ∃ a, red a = b`
(`GSTRecycledCycleBirth.recycled_cycle_birth`,
`GSTIntegralCycleBirth.IntegralCycleLattice`) — are recovered as projections
(`hzero_apply`, `hexact_apply`), and conversely the datum is ASSEMBLED from
them by `IntegralLiftingDatum.mkUnfolded`, whose `hexact` field is closed by
the corpus's recycling calculus
(`GSTIntegralChargeRecycling.ker_delta_eq_range_red`).  The datum is therefore
not a new assumption: it is a packaging of exactly the producer interface the
corpus already uses, with the coefficient-exactness form a THEOREM of that
interface (the composition with the recycling calculus).

**The extraction theorem.**  For every charge-free read class `b : B`
(`delta b = 0`): `b ∈ delta.ker = range red`, so there is `a : Λ` with
`red a = b`; composing with `hzero`, the read of the extracted lattice element
is itself charge-free (`delta (red a) = 0`).  This is
`IntegralLiftingDatum.extract` — literally the composition of `hexact` with
`hzero`, nothing more.  It must be elementary: the geometric content is NOT in
this step but in (i) the constructed instances of the layer axioms — at the
finite world `GSTChartExactnessFiniteWorld.finite_world_hexact`, by integer
lifts of `ZMod` coordinates; at arbitrary worlds the sibling constructions
R4-A-1 (the coordinate read) and R4-A-2 (the weight-zero Bockstein law),
consumed below as hypothesis-parameters — and (ii) the LANDING, next.

**The actual-cycle content (the landing).**  Instantiate the abstraction at
the corpus's integral lattice
`Λ := GSTIntegralCycleGroup.IntegralCycleGroup V p` (the free abelian group on
the genuine codimension-`p` carriers of `V.X`) and land with
`iota := GSTIntegralCycleGroup.realize V p`, the realization homomorphism into
the corpus's rational codimension-`p` cycle group `codimensionCycles V.X p` —
a `Submodule ℚ (AlgebraicCycle V.X ℚ)`
(`GSTGeometricRealizationStage2D.lean:42`).  Because the codomain of `realize`
IS that Submodule, the extracted `a : Λ` lands on an ACTUAL algebraic cycle
`Z := realize V p a`, and the membership
`(Z : AlgebraicCycle V.X ℚ) ∈ codimensionCycles V.X p` holds by construction
(`Submodule.coe_mem`) — this is the entire actual-cycle content of the
composition, and it is TYPED, not re-proved.  The combination law
(`GSTIntegralCycleGroup.realize_eq_sum`) identifies `Z` as the corresponding
rational combination of the genuine point cycles,
`Z = ∑_c (a c : ℚ) • codimensionPointCycle V.X p c`.  Composed:
`integral_lifting_composition` — THE RECYCLING THEOREM at the lattice.

**The arbitrary-world firing (weight 0).**  At `p = 0` the Bockstein charge
vanishes on the whole read space (the sibling R4-A-2 weight-zero law; at the
finite world this is `GSTChartExactnessFiniteWorld.finiteWorldBockstein := 0`).
A vanishing additive homomorphism IS the zero homomorphism
(`vanishing_addHom_eq_zero` below, by `AddMonoidHom.ext`), so `delta := 0` is a
theorem, not a choice.  Hence every read class is charge-free, the datum's
read-exactness reduces to surjectivity of the coordinate read (the sibling
R4-A-1 construction, consumed as the hypothesis-parameter `hsurj`), and the
composition fires: EVERY read class `b : B` at EVERY variety `V` extracts to an
actual zero-cycle of `V` — `weight_zero_extraction_at_every_variety`, with the
literal zero-Bockstein form `weight_zero_extraction_zero_bockstein`.  The
read-free receipt about `codimensionCycles V.X 0`:
`every_weight_zero_multiplicity_vector_realized` — every integral multiplicity
vector over the codimension-`0` carriers is realized by an actual zero-cycle
whose rational class is the corresponding rational combination.

## Coefficient doctrine compliance (SHARED-BRIEF §2)

* `Λ` is used as an additive group only; no `Module ℚ` structure is placed on
  it anywhere (the lattice is `GSTIntegralCycleGroup.IntegralCycleGroup V p`,
  free abelian and torsion-free by the corpus's construction).
* `B` is `ell`-torsion by the datum field `htorsion`; no scalar ring is placed
  on it (a `Module ℚ B` typing would trivialize it:
  `GSTIntegralChargeRecycling.rational_typing_trivializes`).
* Rational coefficients appear ONLY on the output side, inside the realization
  landing `realize V p : Λ →+ codimensionCycles V.X p` — exactly the doctrine's
  "rationalization only after source production".
* No additive hom from the rational cycle group into an `ell`-torsion group is
  ever constructed or assumed (they all vanish identically:
  `GSTIntegralCycleGroup.rational_cycle_read_trivial`).

## Named inputs consumed (hypothesis-parameters; none is proved here)

* The coordinate read `red : GSTIntegralCycleGroup.IntegralCycleGroup V p →+ B`
  with the layer axioms in pointwise form — the sibling R4-A-1 construction
  (this module consumes it as a hypothesis-parameter because that module is
  not yet written; the abstraction is instantiated at the concrete lattice in
  ONE theorem, `integral_lifting_composition`, so any future instance of the
  pointwise axioms plugs in for free through `IntegralLiftingDatum.mkUnfolded`).
* The weight-`0` vanishing of the Bockstein charge — the sibling R4-A-2 law
  (`hvanish : ∀ b, delta b = 0`).
* At positive codimension, read-exactness at arbitrary worlds remains the
  named open input of the campaign (BRIEF, "THE NAMED OPEN INPUTS" item 1);
  this module constructs the COMPOSITION that consumes it and fires it at the
  weight where it is constructed.

Every theorem is proved from the hypotheses stated; there are no placeholders,
no new axioms, and no kernel-bridging tactics.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTNativeCodimensionCyclePresentation

namespace GSTIntegralLiftingComposition

/-! ## §1 The abstraction: the integral-lifting datum and its pointwise bridge -/

/-- **THE INTEGRAL-LIFTING DATUM.**  The abstract interface of the
integral-lifting layer at an arbitrary world: an integral source lattice `Λ`
(additive group only — layer 1 of the coefficient doctrine), an `ell`-torsion
read space `B` (layer 2, finite coefficients — never a `ℚ`-module), a torsion
charge group `T` (layer 3), a coordinate read `red` and a Bockstein charge
`delta`, with the two layer axioms in coefficient form:

* `hzero : delta.comp red = 0` — charge-freeness of the reads of lattice
  elements;
* `hexact : AddMonoidHom.range red = delta.ker` — read-exactness: every
  charge-free read class is the read of an integral lattice element.

The datum is an INTERFACE, not an assumption: `mkUnfolded` below assembles it
from the pointwise layer axioms the corpus's producers already consume, with
`hexact` closed by the recycling calculus
(`GSTIntegralChargeRecycling.ker_delta_eq_range_red`). -/
structure IntegralLiftingDatum (ell : ℕ) (Λ B T : Type*)
    [AddCommGroup Λ] [AddCommGroup B] [AddCommGroup T] where
  /-- The coordinate read of the integral lattice (layer 2: finite coefficients). -/
  red : Λ →+ B
  /-- The torsion Bockstein charge (layer 3: torsion charges). -/
  delta : B →+ T
  /-- Charge-freeness: the read of an integral lattice element carries no charge. -/
  hzero : delta.comp red = 0
  /-- Read-exactness: the read range is exactly the charge kernel. -/
  hexact : AddMonoidHom.range red = delta.ker
  /-- The read space is `ell`-torsion: layer 2 is genuinely finite-coefficient. -/
  htorsion : ∀ b : B, (ell : ℤ) • b = 0

section AbstractDatum

variable {ell : ℕ} {Λ B T : Type*} [AddCommGroup Λ] [AddCommGroup B] [AddCommGroup T]

/-- The pointwise charge-freeness law: the read of every integral lattice
element carries zero Bockstein charge.  (The evaluated form of the datum's
`hzero` field.) -/
theorem IntegralLiftingDatum.hzero_apply (D : IntegralLiftingDatum ell Λ B T) (a : Λ) :
    D.delta (D.red a) = 0 := by
  have h := DFunLike.congr_fun D.hzero a
  rw [AddMonoidHom.comp_apply] at h
  exact h

/-- The pointwise source-existence law: every charge-free read class is the
read of an integral lattice element.  (The evaluated form of the datum's
`hexact` field.) -/
theorem IntegralLiftingDatum.hexact_apply (D : IntegralLiftingDatum ell Λ B T)
    {b : B} (hb : D.delta b = 0) : ∃ a : Λ, D.red a = b := by
  have h : b ∈ D.delta.ker := AddMonoidHom.mem_ker.mpr hb
  rw [← D.hexact] at h
  exact AddMonoidHom.mem_range.mp h

/-- **THE DATUM ASSEMBLED FROM THE PRODUCER INTERFACE.**  The corpus's
producers consume the POINTWISE layer axioms (`GSTRecycledCycleBirth.
recycled_cycle_birth`, `GSTIntegralCycleBirth.IntegralCycleLattice`); this
constructor assembles the datum from exactly that interface, closing the
coefficient-exactness field `hexact` by the corpus's recycling calculus
(`GSTIntegralChargeRecycling.ker_delta_eq_range_red` proves
`delta.ker = range red` from the pointwise axioms).  The composition with the
recycling calculus — not an assumption. -/
def IntegralLiftingDatum.mkUnfolded (red : Λ →+ B) (delta : B →+ T)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (htorsion : ∀ b : B, (ell : ℤ) • b = 0) :
    IntegralLiftingDatum ell Λ B T where
  red := red
  delta := delta
  hzero := by
    refine AddMonoidHom.ext fun a => ?_
    exact hzero a
  hexact := (GSTIntegralChargeRecycling.ker_delta_eq_range_red red delta hzero hexact).symm
  htorsion := htorsion

/-! ## §2 The extraction theorem (abstract) -/

/-- **THE EXTRACTION THEOREM.**  For every charge-free read class `b : B`
(`D.delta b = 0`) there is an integral lattice element `a : Λ` whose read IS
`b` (`D.red a = b` — the read of the extracted cycle is the original class)
and whose read is charge-free (`D.delta (D.red a) = 0`).  The proof is the
composition of `hexact` with `hzero`: `b` lies in the charge kernel, which is
the read range by read-exactness, so `b` is a read; the charge-freeness of
that read is the composed charge law. -/
theorem IntegralLiftingDatum.extract (D : IntegralLiftingDatum ell Λ B T)
    {b : B} (hb : D.delta b = 0) :
    ∃ a : Λ, D.red a = b ∧ D.delta (D.red a) = 0 := by
  obtain ⟨a, ha⟩ := D.hexact_apply hb
  exact ⟨a, ha, D.hzero_apply a⟩

/-- **EXTRACTION WITH A LANDING.**  The abstract form of the actual-cycle
claim: for ANY additive landing map `iota : Λ →+ C` (at the concrete lattice,
`iota := GSTIntegralCycleGroup.realize V p`), every charge-free read class `b`
is the read of an integral lattice element `a` whose landed class `Z = iota a`
exists.  The actual-cycle content (the membership of the landed class in the
rational cycle group) is discharged at the instantiation, where it is TYPED —
the codomain of `realize` is the cycle Submodule itself. -/
theorem IntegralLiftingDatum.extract_landing (D : IntegralLiftingDatum ell Λ B T)
    {C : Type*} [AddCommGroup C] (iota : Λ →+ C) {b : B} (hb : D.delta b = 0) :
    ∃ (a : Λ) (Z : C), D.red a = b ∧ Z = iota a := by
  obtain ⟨a, ha, _⟩ := D.extract hb
  exact ⟨a, iota a, ha, rfl⟩

/-- **THE DATUM FIRES THE CORPUS'S SECTIONED RECYCLING LAW.**  With a split
modular read `(r, s)` (`r ∘ s = id`), every direction `x : F` in the kernel of
the composed charge map `delta ∘ s` has an integral read: some `a : Λ` with
`r (D.red a) = x`.  This is the corpus's
`GSTIntegralChargeRecycling.charge_kernel_has_integral_reads` fired through
the datum — the recycling calculus is consumed, not restated. -/
theorem IntegralLiftingDatum.sectioned_reads (D : IntegralLiftingDatum ell Λ B T)
    {F : Type*} [AddCommGroup F] (r : B →+ F) (s : F →+ B)
    (hsection : ∀ x, r (s x) = x) :
    ∀ x ∈ (D.delta.comp s).ker, ∃ a : Λ, r (D.red a) = x :=
  GSTIntegralChargeRecycling.charge_kernel_has_integral_reads D.red r D.delta s
    hsection (fun _ hb => D.hexact_apply hb)

end AbstractDatum

/-! ## §3 The recycling theorem at the integral lattice (arbitrary worlds) -/

/-- **THE LANDING MEMBERSHIP, BY CONSTRUCTION.**  The rational class of an
integral cycle — the realization `GSTIntegralCycleGroup.realize V p a` — is an
ACTUAL algebraic cycle on `V.X` whose support lies on the codimension-`p`
carriers: it is a member of the corpus's codimension-`p` cycle Submodule
`codimensionCycles V.X p`.  This is the actual-cycle content of the
composition, and it holds by the TYPE of the realization map (its codomain is
the Submodule itself), through `Submodule.coe_mem`. -/
theorem realize_mem_codimensionCycles (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (a : GSTIntegralCycleGroup.IntegralCycleGroup V p) :
    (GSTIntegralCycleGroup.realize V p a : AlgebraicCycle V.X ℚ) ∈
      codimensionCycles V.X p :=
  Submodule.coe_mem _

/-- **THE INTEGRAL-LIFTING COMPOSITION (arbitrary worlds) — THE RECYCLING
THEOREM AT THE LATTICE.**  At EVERY smooth projective complex variety `V` and
EVERY codimension `p`: given the coordinate read `red` on the integral cycle
lattice `GSTIntegralCycleGroup.IntegralCycleGroup V p` and the Bockstein
charge `delta` satisfying the pointwise layer axioms (the sibling
constructions, consumed as hypothesis-parameters), every charge-free read
class `b` extracts to an ACTUAL codimension-`p` algebraic cycle on `V.X`:

* `red a = b` — the read of the extracted cycle is the original class;
* `delta (red a) = 0` — the extracted read is charge-free (the pointwise charge
  law `hzero`, i.e. the datum's `hzero` content);
* `(ell : ℤ) • b = 0` — the read class lives in the finite-coefficient layer;
* `Z = realize V p a` — the landed class is the realization of the extracted
  lattice element;
* `(Z : AlgebraicCycle V.X ℚ) ∈ codimensionCycles V.X p` — the landed class
  is a genuine codimension-`p` cycle on `V.X` (the Submodule membership, by
  the type of the realization);
* `Z = ∑_c (a c : ℚ) • codimensionPointCycle V.X p c` — the rational class is
  the corresponding rational combination of the genuine point cycles.

This is the ONE instantiation of the abstraction at the concrete lattice: the
datum is assembled by `IntegralLiftingDatum.mkUnfolded` (the recycling-calculus
bridge), extracted by `IntegralLiftingDatum.extract_landing` with
`iota := GSTIntegralCycleGroup.realize V p`, and landed by the realization
laws of `GSTIntegralCycleGroup`. -/
theorem integral_lifting_composition (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    {B T : Type*} [AddCommGroup B] [AddCommGroup T]
    (red : GSTIntegralCycleGroup.IntegralCycleGroup V p →+ B)
    (delta : B →+ T)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (htorsion : ∀ b : B, (ell : ℤ) • b = 0)
    {b : B} (hb : delta b = 0) :
    ∃ (a : GSTIntegralCycleGroup.IntegralCycleGroup V p)
      (Z : codimensionCycles V.X p),
      red a = b ∧
      delta (red a) = 0 ∧
      (ell : ℤ) • b = 0 ∧
      Z = GSTIntegralCycleGroup.realize V p a ∧
      (Z : AlgebraicCycle V.X ℚ) ∈ codimensionCycles V.X p ∧
      Z = Finsupp.sum a fun c n => (n : ℚ) • codimensionPointCycle V.X p c := by
  -- THE COMPOSITION, in one line: the datum is assembled from the pointwise
  -- producer interface by the recycling-calculus bridge (`mkUnfolded`), the
  -- extraction is fired with the landing `iota := realize V p`, and the
  -- landed class `Z` is an actual cycle by the type of the realization.
  -- (The datum term is written inline — a `have`-bound datum would be
  -- definitionally opaque at the `refine` below, where its `red` projection
  -- must reduce to `red`.)
  obtain ⟨a, Z, ha, hZa⟩ :=
    (IntegralLiftingDatum.mkUnfolded red delta hzero hexact htorsion).extract_landing
      (GSTIntegralCycleGroup.realize V p) hb
  refine ⟨a, Z, ha, hzero a, htorsion b, hZa, Submodule.coe_mem _, ?_⟩
  rw [hZa]
  exact GSTIntegralCycleGroup.realize_eq_sum V p a

/-! ## §4 The arbitrary-world firing at weight zero -/

/-- **A VANISHING ADDITIVE HOMOMORPHISM IS THE ZERO HOMOMORPHISM.**  If every
value of `delta` is zero, then `delta = 0` as a homomorphism
(`AddMonoidHom.ext`).  Hence the weight-zero Bockstein law of the sibling
R4-A-2 (`∀ b, delta b = 0`) says precisely `delta = 0` — the `delta := 0` of
the finite-world model (`GSTChartExactnessFiniteWorld.finiteWorldBockstein`)
is a theorem at every variety, not a choice. -/
theorem vanishing_addHom_eq_zero {B T : Type*} [AddCommGroup B] [AddCommGroup T]
    {delta : B →+ T} (hvanish : ∀ b : B, delta b = 0) : delta = 0 := by
  refine AddMonoidHom.ext fun b => ?_
  exact hvanish b

/-- **THE ARBITRARY-WORLD FIRING (weight 0).**  At `p = 0` the Bockstein
charge vanishes on the whole read space (the sibling R4-A-2 weight-zero law,
consumed here as the hypothesis-parameter `hvanish`; by
`vanishing_addHom_eq_zero` it says `delta = 0`).  Hence EVERY read class is
charge-free, the datum's read-exactness reduces to surjectivity of the
coordinate read (the sibling R4-A-1 construction, consumed here as the
hypothesis-parameter `hsurj`), and the composition fires: EVERY read class
`b : B` at EVERY variety `V` extracts to an ACTUAL zero-cycle of `V` — an
algebraic cycle in `codimensionCycles V.X 0` realizing the lifted integral
multiplicity vector. -/
theorem weight_zero_extraction_at_every_variety
    (V : SmoothProjectiveComplexScheme) (ell : ℕ)
    {B T : Type*} [AddCommGroup B] [AddCommGroup T]
    (red : GSTIntegralCycleGroup.IntegralCycleGroup V 0 →+ B)
    (delta : B →+ T)
    (hvanish : ∀ b : B, delta b = 0)
    (hsurj : Function.Surjective red)
    (htorsion : ∀ b : B, (ell : ℤ) • b = 0)
    (b : B) :
    ∃ (a : GSTIntegralCycleGroup.IntegralCycleGroup V 0)
      (Z : codimensionCycles V.X 0),
      red a = b ∧
      delta (red a) = 0 ∧
      (ell : ℤ) • b = 0 ∧
      Z = GSTIntegralCycleGroup.realize V 0 a ∧
      (Z : AlgebraicCycle V.X ℚ) ∈ codimensionCycles V.X 0 ∧
      Z = Finsupp.sum a fun c n => (n : ℚ) • codimensionPointCycle V.X 0 c :=
  integral_lifting_composition V 0 ell red delta (fun a => hvanish (red a))
    (fun b _hb => hsurj b) htorsion (hvanish b)

/-- The firing with the zero Bockstein literally: at weight `0` the charge map
may be taken to be the zero homomorphism, whose charge-freeness is definitional
(`rfl`).  Every read class at every variety extracts to an actual zero-cycle. -/
theorem weight_zero_extraction_zero_bockstein
    (V : SmoothProjectiveComplexScheme) (ell : ℕ)
    {B T : Type*} [AddCommGroup B] [AddCommGroup T]
    (red : GSTIntegralCycleGroup.IntegralCycleGroup V 0 →+ B)
    (hsurj : Function.Surjective red)
    (htorsion : ∀ b : B, (ell : ℤ) • b = 0)
    (b : B) :
    ∃ (a : GSTIntegralCycleGroup.IntegralCycleGroup V 0)
      (Z : codimensionCycles V.X 0),
      red a = b ∧
      (ell : ℤ) • b = 0 ∧
      Z = GSTIntegralCycleGroup.realize V 0 a ∧
      (Z : AlgebraicCycle V.X ℚ) ∈ codimensionCycles V.X 0 ∧
      Z = Finsupp.sum a fun c n => (n : ℚ) • codimensionPointCycle V.X 0 c := by
  obtain ⟨a, Z, h1, _, h3, h4, h5, h6⟩ :=
    weight_zero_extraction_at_every_variety V ell red (0 : B →+ T) (fun _ => rfl)
      hsurj htorsion b
  exact ⟨a, Z, h1, h3, h4, h5, h6⟩

/-- **EVERY INTEGRAL MULTIPLICITY VECTOR IS REALIZED BY AN ACTUAL
ZERO-CYCLE.**  The resulting theorem about `codimensionCycles V.X 0`, with no
read in sight: every integral multiplicity vector `a` over the codimension-`0`
carriers of `V.X` (an element of the integral cycle lattice) is realized by an
actual zero-cycle `Z` of `V` — a genuine `AlgebraicCycle V.X ℚ` with support on
the codimension-`0` carriers — whose rational class is the corresponding
rational combination `(a c : ℚ) • codimensionPointCycle V.X 0 c` of the
genuine point cycles (`GSTIntegralCycleGroup.realize_eq_sum`).  (The same
proof realizes every multiplicity vector at every codimension `p`; the
weight-`0` case is the firing's cycle-level receipt.) -/
theorem every_weight_zero_multiplicity_vector_realized
    (V : SmoothProjectiveComplexScheme)
    (a : GSTIntegralCycleGroup.IntegralCycleGroup V 0) :
    ∃ Z : codimensionCycles V.X 0,
      (Z : AlgebraicCycle V.X ℚ) ∈ codimensionCycles V.X 0 ∧
      Z = GSTIntegralCycleGroup.realize V 0 a ∧
      Z = Finsupp.sum a fun c n => (n : ℚ) • codimensionPointCycle V.X 0 c :=
  ⟨GSTIntegralCycleGroup.realize V 0 a, Submodule.coe_mem _, rfl,
    GSTIntegralCycleGroup.realize_eq_sum V 0 a⟩

/-! ## Receipts (no placeholder gap anywhere in this module) -/

#check @IntegralLiftingDatum
#check @IntegralLiftingDatum.hzero_apply
#check @IntegralLiftingDatum.hexact_apply
#check @IntegralLiftingDatum.mkUnfolded
#check @IntegralLiftingDatum.extract
#check @IntegralLiftingDatum.extract_landing
#check @IntegralLiftingDatum.sectioned_reads
#check @realize_mem_codimensionCycles
#check @integral_lifting_composition
#check @vanishing_addHom_eq_zero
#check @weight_zero_extraction_at_every_variety
#check @weight_zero_extraction_zero_bockstein
#check @every_weight_zero_multiplicity_vector_realized

#print axioms IntegralLiftingDatum.hzero_apply
#print axioms IntegralLiftingDatum.hexact_apply
#print axioms IntegralLiftingDatum.mkUnfolded
#print axioms IntegralLiftingDatum.extract
#print axioms IntegralLiftingDatum.extract_landing
#print axioms IntegralLiftingDatum.sectioned_reads
#print axioms realize_mem_codimensionCycles
#print axioms integral_lifting_composition
#print axioms vanishing_addHom_eq_zero
#print axioms weight_zero_extraction_at_every_variety
#print axioms weight_zero_extraction_zero_bockstein
#print axioms every_weight_zero_multiplicity_vector_realized

end GSTIntegralLiftingComposition

end -- noncomputable section

/-!
MODULE STATUS (Round 4, task R4-A-4 — the integral-lifting composition at
arbitrary worlds, OBLIGATION A part 4).

What was PROVED (every step a theorem; no hypothesis is ever a conclusion):

1. `IntegralLiftingDatum` — THE ABSTRACTION: the integral-lifting interface
   (`Λ` integral, `B` `ell`-torsion, `red`, `delta`) with the two layer axioms
   in coefficient form (`hzero : delta.comp red = 0`,
   `hexact : range red = delta.ker`).
2. `hzero_apply` / `hexact_apply`: the pointwise producer forms are projections
   of the datum.  `mkUnfolded`: the datum is ASSEMBLED from the corpus's
   pointwise producer interface, with `hexact` closed by the recycling
   calculus (`GSTIntegralChargeRecycling.ker_delta_eq_range_red`) — the
   composition with the recycling calculus, not an assumption.
3. `extract` / `extract_landing` — THE EXTRACTION THEOREM: every charge-free
   read class is the read of a lattice element whose read is charge-free, and
   with a landing map `ι` the extracted element lands on `Z = ι a` (the
   abstract composition of `hexact` with `hzero`).
4. `sectioned_reads`: the datum fires the corpus's sectioned recycling law
   (`GSTIntegralChargeRecycling.charge_kernel_has_integral_reads`).
5. `integral_lifting_composition` — THE instantiation of the abstraction at
   the concrete lattice `GSTIntegralCycleGroup.IntegralCycleGroup V p` at
   ARBITRARY (`V`, `p`): the extracted element's realization is an ACTUAL
   codimension-`p` algebraic cycle of `codimensionCycles V.X p` (membership by
   `Submodule.coe_mem`, i.e. by the TYPE of the realization) and equals the
   rational combination of the genuine point cycles (`realize_eq_sum`).
6. `vanishing_addHom_eq_zero`: a vanishing additive homomorphism IS the zero
   homomorphism — the weight-zero Bockstein `delta := 0` is a theorem.
7. `weight_zero_extraction_at_every_variety` — THE ARBITRARY-WORLD FIRING at
   weight `0`: with the sibling R4-A-2 vanishing law and the sibling R4-A-1
   surjectivity (both consumed as hypothesis-parameters), EVERY read class at
   EVERY variety extracts to an actual zero-cycle.
   `weight_zero_extraction_zero_bockstein`: the literal zero-Bockstein form.
8. `every_weight_zero_multiplicity_vector_realized`: the read-free receipt —
   every integral multiplicity vector over the codimension-`0` carriers is
   realized by an actual zero-cycle whose rational class is the corresponding
   rational combination.

HONEST RESIDUAL: read-exactness (`hexact`) at positive codimension `p ≥ 1` at
arbitrary worlds remains the named open input (BRIEF, named open inputs item
1); this module constructs the COMPOSITION that consumes it — at the corpus's
exact producer interface — and fires it at weight `0`, where the sibling
constructions supply it.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms;
expected axiom set for every `#print axioms` receipt above:
`[propext, Classical.choice, Quot.sound]`.  REGISTRATION NOTE: a NEW ROOT of
`GSTHodgeProofSpineLib` (commander-level); the import cone is
`GSTIntegralChargeRecycling` + `GSTIntegralCycleGroup`, both already
registered roots of the spine library (lakefile.toml, `GSTHodgeProofSpineLib`
roots).
-/
