/-!
# E-3 — EXOTIC-SPACE NAVIGATION AS A SOURCE-EXISTENCE CONSTRUCTION

## The mechanism (execution-order item 5, abstract navigation law)

The owner's exotic lane (`GSTOwnerExoticNavigation.lean`: the navigation gate
keeps only the surviving hole channels; `GSTOwnerExoticGluing.lean`: the
boundary-read interface with cut repair and the surjective return of a
nilpotent tower; `GSTOwnerExoticStage2G.lean`,
`GSTOwnerExoticPersistentWave.lean` and siblings) navigates around an
ambient obstruction: instead of fighting the ambient charge, one moves to an
alternative (exotic, satellite) space on which the charge vanishes
identically, extracts the sources there, and transports them back.

This module proves the abstract navigation law behind that maneuver. The
ambient chart carries a read `red : A →+ B` and a charge `delta : B →+ T`
(the AMBIENT obstruction: `delta` may be nonzero on `B`, and on the ambient
chart the corpus exactness law `hexact : ∀ b, delta b = 0 → ∃ a, red a = b`
only produces sources for the charge-free classes). The exotic satellite
carries its own read `redE : A →+ BE` and charge `deltaE : BE →+ TE` with the
VANISHING charge law `hzeroE : ∀ b, deltaE b = 0`: the satellite has no
obstruction at all, so the charge hypothesis of the exactness law is
discharged unconditionally (`satellite_exact_of_vanishing_charge`) and every
satellite read class has an actual integral source
(`hexactE : ∀ b, ∃ a, redE a = b`). The transport `π : BE →+ B` lands
satellite reads back into the ambient read space, with the compatibility
`hπ : ∀ a, red a = π (redE a)`: the ambient read factors through the
satellite read.

The composition is honest and `τ`-free: sources are extracted on the
satellite (where the charge vanishes) and transported back by `π` along
`hπ`. No ambient endomorphism of the source lattice is needed.

## Why this bypasses the ambient obstruction

The ambient charge `delta` NEVER appears in the source extraction. The core
law `exotic_navigation_law_of_exact` consumes only `hexactE` and `hπ` —
neither `delta` nor `deltaE` occurs in its statement. Consequently:

* `exotic_navigation_law`: every satellite class `b : BE` is the transport
  of an actual ambient cycle read: `∃ a : A, red a = π b`;
* `ambient_sources_of_exotic`: if `π` is surjective onto the ambient read
  space, EVERY ambient class is realized by an actual cycle — even at
  classes where the ambient charge is nonzero;
* `exotic_bypass`: the conclusion is invariant under replacing the ambient
  charge by an arbitrary charge `delta' : B →+ T` — the obstruction lived on
  `B`, the sources came from `BE`;
* `exotic_bypass_of_live_charge`: the receipt with the obstruction live:
  even when `delta b₀ ≠ 0` at some `b₀`, sources land;
* `landed_charge`, `landed_charge_free`, `exotic_sources_charge_free`: the
  charge-landing receipts — the landed cycles carry charge
  `delta (π b)`, and if additionally the transport lands in the charge-free
  locus (`hδπ`), the landed cycles are charge-free.

## The gluing face (multi-satellite)

`ExoticGluing` models the corpus's `GSTOwnerExoticGluing` semantics
abstractly: two satellites over the same ambient chart (their ambient reads
agree, `hred`) whose transports cover the ambient read space (`hcover`).
`glued_navigation`: under the cover, every ambient class has an actual
cycle source, by case analysis and the single-satellite law. The charge
receipt `glued_charge_free` lands charge-free sources when both transports
land in the charge-free locus of the ambient charge.

## The honest geometric inputs the application must supply

The abstract law is unconditional; an application must construct:

1. the satellite space `BE` with the VANISHING charge `hzeroE` (the exotic
   space has no obstruction — this is what makes the next item attainable);
2. the satellite source-completeness `hexactE` (on the satellite the
   charge-conditioned exactness becomes unconditional via
   `satellite_exact_of_vanishing_charge`; the application still owes the
   charge-conditioned exactness itself);
3. the transport `π` with the factorization compatibility `hπ`;
4. for the surjectivity form, the surjectivity of `π`; for the gluing form,
   the two-satellite cover `hcover` and the read agreement `hred`.

## Coefficient-layer doctrine (audit defect 1)

All layers are additive: the source lattice `A` and the read spaces `B`,
`BE` are `AddCommGroup`s with NO `Module ℚ` structure; the charges `delta`,
`deltaE` are additive homomorphisms into additive groups. No rational
coefficients appear anywhere in the source construction.
-/

import Mathlib

noncomputable section

namespace GSTExoticNavigationSource

/-! ## §1 The navigation datum -/

/-- The abstract exotic-navigation datum. The ambient chart has read `red`
into `B` and charge `delta` into `T` (the ambient obstruction, which may be
nonzero). The exotic satellite has read `redE` into `BE` and charge `deltaE`
into `TE` with the vanishing law `hzeroE`; the satellite is source-complete
(`hexactE`: every satellite class is the read of an actual cycle of the
SAME source lattice `A`). The transport `π : BE →+ B` lands satellite reads
back into the ambient read space, and `hπ` says the ambient read factors
through the satellite read along `π`. -/
structure ExoticNavigation (A B T BE TE : Type*) [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] [AddCommGroup BE] [AddCommGroup TE] :
    Type* where
  /-- The ambient finite-coefficient read of actual cycles. -/
  red : A →+ B
  /-- The ambient charge (the obstruction; no vanishing is assumed). -/
  delta : B →+ T
  /-- The exotic satellite's read of the same actual cycles. -/
  redE : A →+ BE
  /-- The exotic satellite's charge. -/
  deltaE : BE →+ TE
  /-- The satellite-to-ambient read transport. -/
  π : BE →+ B
  /-- The vanishing charge law: the exotic space has no obstruction. -/
  hzeroE : ∀ b : BE, deltaE b = 0
  /-- Satellite source-completeness: every satellite class is the read of an
  actual cycle. (On the satellite the charge hypothesis of the corpus
  exactness law is discharged by `hzeroE` — see
  `satellite_exact_of_vanishing_charge`.) -/
  hexactE : ∀ b : BE, ∃ a : A, redE a = b
  /-- Transport compatibility: the ambient read factors through the
  satellite read along the transport. -/
  hπ : ∀ a : A, red a = π (redE a)

/-- The corpus bridge: a charge-conditioned exactness law becomes
UNCONDITIONAL on a space whose charge vanishes identically. This is the
precise sense in which the exotic space has no obstruction: every read
class is charge-free there, so charge-free source extraction extracts
everything. -/
theorem satellite_exact_of_vanishing_charge {A BE TE : Type*} [AddCommGroup A]
    [AddCommGroup BE] [AddCommGroup TE] (redE : A →+ BE) (deltaE : BE →+ TE)
    (hzeroE : ∀ b : BE, deltaE b = 0)
    (hexactIf : ∀ b : BE, deltaE b = 0 → ∃ a : A, redE a = b) :
    ∀ b : BE, ∃ a : A, redE a = b :=
  fun b => hexactIf b (hzeroE b)

/-! ## §2 The navigation law -/

/-- The core navigation law, stated with only the two fields it actually
consumes: satellite source-completeness and the factorization. NEITHER the
ambient charge `delta` NOR the satellite charge `deltaE` appears here — this
is the formal root of the obstruction bypass. -/
theorem exotic_navigation_law_of_exact {A B BE : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup BE] (red : A →+ B) (redE : A →+ BE)
    (π : BE →+ B) (hexactE : ∀ b : BE, ∃ a : A, redE a = b)
    (hπ : ∀ a : A, red a = π (redE a)) :
    ∀ b : BE, ∃ a : A, red a = π b := by
  intro b
  obtain ⟨a, ha⟩ := hexactE b
  exact ⟨a, by rw [hπ a, ha]⟩

/-- **The exotic navigation law.** Every satellite read class is the
transport of the read of an actual cycle of the source lattice. -/
theorem exotic_navigation_law {A B T BE TE : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] [AddCommGroup BE] [AddCommGroup TE]
    (N : ExoticNavigation A B T BE TE) :
    ∀ b : BE, ∃ a : A, N.red a = N.π b :=
  exotic_navigation_law_of_exact N.red N.redE N.π N.hexactE N.hπ

/-- Range form of the navigation law: the transport's image consists of
reads of actual cycles. -/
theorem exotic_range_landing {A B T BE TE : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] [AddCommGroup BE] [AddCommGroup TE]
    (N : ExoticNavigation A B T BE TE) :
    Set.range (N.π : BE → B) ⊆ Set.range (N.red : A → B) := by
  intro b hb
  obtain ⟨bE, rfl⟩ := hb
  obtain ⟨a, ha⟩ := exotic_navigation_law N bE
  exact ⟨a, ha⟩

/-- **Surjectivity form.** If the transport is surjective onto the ambient
read space, then every ambient class — charge-free or not — is the read of
an actual cycle. The ambient charge plays no role. -/
theorem ambient_sources_of_exotic {A B T BE TE : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] [AddCommGroup BE] [AddCommGroup TE]
    (N : ExoticNavigation A B T BE TE)
    (hπsurj : Function.Surjective (N.π : BE → B)) :
    ∀ b : B, ∃ a : A, N.red a = b := by
  intro b
  obtain ⟨bE, hbE⟩ := hπsurj b
  obtain ⟨a, ha⟩ := exotic_navigation_law N bE
  exact ⟨a, by rw [ha, hbE]⟩

/-- `Function.Surjective` packaging of `ambient_sources_of_exotic`. -/
theorem ambient_read_surjective_of_exotic {A B T BE TE : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup T] [AddCommGroup BE]
    [AddCommGroup TE] (N : ExoticNavigation A B T BE TE)
    (hπsurj : Function.Surjective (N.π : BE → B)) :
    Function.Surjective (N.red : A → B) := by
  intro b
  exact ambient_sources_of_exotic N hπsurj b

/-! ## §3 The obstruction-bypass receipts -/

/-- Charge replacement: the navigation datum with the ambient charge
replaced by an arbitrary charge `delta'`. The navigation mechanism never
consults the ambient charge, so the replacement changes nothing relevant. -/
def ExoticNavigation.withCharge {A B T BE TE : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] [AddCommGroup BE] [AddCommGroup TE]
    (N : ExoticNavigation A B T BE TE) (delta' : B →+ T) :
    ExoticNavigation A B T BE TE where
  red := N.red
  delta := delta'
  redE := N.redE
  deltaE := N.deltaE
  π := N.π
  hzeroE := N.hzeroE
  hexactE := N.hexactE
  hπ := N.hπ

@[simp] theorem withCharge_red {A B T BE TE : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] [AddCommGroup BE] [AddCommGroup TE]
    (N : ExoticNavigation A B T BE TE) (delta' : B →+ T) :
    (N.withCharge delta').red = N.red := rfl

@[simp] theorem withCharge_π {A B T BE TE : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] [AddCommGroup BE] [AddCommGroup TE]
    (N : ExoticNavigation A B T BE TE) (delta' : B →+ T) :
    (N.withCharge delta').π = N.π := rfl

/-- **The bypass receipt.** The source-existence conclusion holds with the
ambient charge replaced by an ARBITRARY charge `delta' : B →+ T` (no
vanishing, no hypothesis on `delta'`). The obstruction lived on the ambient
read space `B`; the sources came from the satellite `BE`; the charge never
entered the extraction. -/
theorem exotic_bypass {A B T BE TE : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup T] [AddCommGroup BE] [AddCommGroup TE]
    (N : ExoticNavigation A B T BE TE) (delta' : B →+ T)
    (hπsurj : Function.Surjective (N.π : BE → B)) :
    ∀ b : B, ∃ a : A, N.red a = b := by
  have h1 : Function.Surjective ((N.withCharge delta').π : BE → B) := by
    rw [withCharge_π]
    exact hπsurj
  have h2 := ambient_sources_of_exotic (N.withCharge delta') h1
  rwa [withCharge_red] at h2

/-- The live-obstruction receipt: even when the ambient charge is NONZERO at
some class `b₀` (the obstruction is real, not hypothetical), every ambient
class is still the read of an actual cycle. -/
theorem exotic_bypass_of_live_charge {A B T BE TE : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] [AddCommGroup BE] [AddCommGroup TE]
    (N : ExoticNavigation A B T BE TE)
    (hπsurj : Function.Surjective (N.π : BE → B)) (b₀ : B) (hδ : N.delta b₀ ≠ 0) :
    ∀ b : B, ∃ a : A, N.red a = b :=
  ambient_sources_of_exotic N hπsurj

/-! ## §4 The charge-landing receipts -/

/-- Every actual cycle's ambient charge is the charge of its transported
satellite read (a direct consequence of the factorization `hπ`). -/
theorem landed_charge {A B T BE TE : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup T] [AddCommGroup BE] [AddCommGroup TE]
    (N : ExoticNavigation A B T BE TE) (a : A) :
    N.delta (N.red a) = N.delta (N.π (N.redE a)) := by
  rw [N.hπ a]

/-- If the transport lands in the charge-free locus of the ambient charge
(`hδπ`), then EVERY actual cycle has vanishing ambient charge. -/
theorem landed_charge_free {A B T BE TE : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] [AddCommGroup BE] [AddCommGroup TE]
    (N : ExoticNavigation A B T BE TE) (hδπ : ∀ b : BE, N.delta (N.π b) = 0)
    (a : A) : N.delta (N.red a) = 0 := by
  rw [N.hπ a]
  exact hδπ _

/-- Combined source-and-charge receipt: under `hδπ`, every satellite class
is transported by an actual cycle whose ambient charge vanishes. -/
theorem exotic_sources_charge_free {A B T BE TE : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] [AddCommGroup BE] [AddCommGroup TE]
    (N : ExoticNavigation A B T BE TE) (hδπ : ∀ b : BE, N.delta (N.π b) = 0)
    (b : BE) : ∃ a : A, N.red a = N.π b ∧ N.delta (N.red a) = 0 := by
  obtain ⟨a, ha⟩ := exotic_navigation_law N b
  refine ⟨a, ha, ?_⟩
  rw [ha]
  exact hδπ b

/-- The satellite's reads are all charge-free (restatement of the vanishing
law at reads of actual cycles). -/
theorem satellite_cycle_reads_charge_free {A B T BE TE : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup T] [AddCommGroup BE]
    [AddCommGroup TE] (N : ExoticNavigation A B T BE TE) (a : A) :
    N.deltaE (N.redE a) = 0 :=
  N.hzeroE _

/-! ## §5 The gluing face (two satellites) -/

/-- The two-satellite gluing datum (the abstract form of the corpus's
`GSTOwnerExoticGluing` semantics): two exotic satellites over the SAME
ambient chart — their ambient reads agree (`hred`) — whose transports cover
the ambient read space (`hcover`). -/
structure ExoticGluing (A B T B₁ T₁ B₂ T₂ : Type*) [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] [AddCommGroup B₁] [AddCommGroup T₁]
    [AddCommGroup B₂] [AddCommGroup T₂] : Type* where
  /-- The first exotic satellite's navigation datum. -/
  nav₁ : ExoticNavigation A B T B₁ T₁
  /-- The second exotic satellite's navigation datum. -/
  nav₂ : ExoticNavigation A B T B₂ T₂
  /-- The two satellites read the same ambient chart. -/
  hred : ∀ a : A, nav₁.red a = nav₂.red a
  /-- The two transports jointly cover the ambient read space. -/
  hcover : ∀ b : B, (∃ b₁ : B₁, nav₁.π b₁ = b) ∨ (∃ b₂ : B₂, nav₂.π b₂ = b)

/-- **Glued navigation.** If every ambient class comes from one of the two
satellite transports, then every ambient class is the read of an actual
cycle. Proof: case split on the cover and apply the single-satellite law. -/
theorem glued_navigation {A B T B₁ T₁ B₂ T₂ : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] [AddCommGroup B₁] [AddCommGroup T₁]
    [AddCommGroup B₂] [AddCommGroup T₂] (G : ExoticGluing A B T B₁ T₁ B₂ T₂) :
    ∀ b : B, ∃ a : A, G.nav₁.red a = b := by
  intro b
  rcases G.hcover b with hb | hb
  · obtain ⟨b₁, hb₁⟩ := hb
    obtain ⟨a, ha⟩ := exotic_navigation_law G.nav₁ b₁
    exact ⟨a, by rw [ha, hb₁]⟩
  · obtain ⟨b₂, hb₂⟩ := hb
    obtain ⟨a, ha⟩ := exotic_navigation_law G.nav₂ b₂
    refine ⟨a, ?_⟩
    rw [G.hred a, ha, hb₂]

/-- `Function.Surjective` packaging of `glued_navigation`. -/
theorem glued_read_surjective {A B T B₁ T₁ B₂ T₂ : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] [AddCommGroup B₁] [AddCommGroup T₁]
    [AddCommGroup B₂] [AddCommGroup T₂] (G : ExoticGluing A B T B₁ T₁ B₂ T₂) :
    Function.Surjective (G.nav₁.red : A → B) := by
  intro b
  exact glued_navigation G b

/-- Glued charge receipt: if both transports land in the charge-free locus
of the ambient charge, the glued sources are charge-free actual cycles. -/
theorem glued_charge_free {A B T B₁ T₁ B₂ T₂ : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup T] [AddCommGroup B₁] [AddCommGroup T₁]
    [AddCommGroup B₂] [AddCommGroup T₂] (G : ExoticGluing A B T B₁ T₁ B₂ T₂)
    (hδπ₁ : ∀ b₁ : B₁, G.nav₁.delta (G.nav₁.π b₁) = 0)
    (hδπ₂ : ∀ b₂ : B₂, G.nav₁.delta (G.nav₂.π b₂) = 0) (b : B) :
    ∃ a : A, G.nav₁.red a = b ∧ G.nav₁.delta (G.nav₁.red a) = 0 := by
  rcases G.hcover b with hb | hb
  · obtain ⟨b₁, hb₁⟩ := hb
    obtain ⟨a, ha⟩ := exotic_navigation_law G.nav₁ b₁
    refine ⟨a, by rw [ha, hb₁], ?_⟩
    rw [ha]
    exact hδπ₁ b₁
  · obtain ⟨b₂, hb₂⟩ := hb
    obtain ⟨a, ha⟩ := exotic_navigation_law G.nav₂ b₂
    refine ⟨a, ?_, ?_⟩
    · rw [G.hred a, ha, hb₂]
    · rw [G.hred a, ha]
      exact hδπ₂ b₂

/-! ## §6 Receipts -/

#check @ExoticNavigation
#check @satellite_exact_of_vanishing_charge
#check @exotic_navigation_law_of_exact
#check @exotic_navigation_law
#check @exotic_range_landing
#check @ambient_sources_of_exotic
#check @ambient_read_surjective_of_exotic
#check @ExoticNavigation.withCharge
#check @withCharge_red
#check @withCharge_π
#check @exotic_bypass
#check @exotic_bypass_of_live_charge
#check @landed_charge
#check @landed_charge_free
#check @exotic_sources_charge_free
#check @satellite_cycle_reads_charge_free
#check @ExoticGluing
#check @glued_navigation
#check @glued_read_surjective
#check @glued_charge_free

#print axioms satellite_exact_of_vanishing_charge
#print axioms exotic_navigation_law_of_exact
#print axioms exotic_navigation_law
#print axioms exotic_range_landing
#print axioms ambient_sources_of_exotic
#print axioms ambient_read_surjective_of_exotic
#print axioms exotic_bypass
#print axioms exotic_bypass_of_live_charge
#print axioms landed_charge
#print axioms landed_charge_free
#print axioms exotic_sources_charge_free
#print axioms satellite_cycle_reads_charge_free
#print axioms glued_navigation
#print axioms glued_read_surjective
#print axioms glued_charge_free

end GSTExoticNavigationSource
