import Mathlib
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import GSTGeometricRealizationStage2F
import GSTG0GateDischargeGAGA
import GSTProjectivePointsGate
import GSTProjectiveHodgeBigrading
import GSTProjectiveAnalyticConnectedness

/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# SWARM-25 / GROUP 4, TASK G4-7 — HCONN AT ARBITRARY OFF-WORLDS
## The connectedness front: the path-connected scaffold at arbitrary V

The reduced R-OFF(0) residue of the amended model-world closure
(`GSTOffWorldWeightZero.lean:588-599`) is the connectedness pin

```
hconn : ∀ V : SmoothProjectiveComplexScheme,
  V ≠ finitePointWorld (M+1) → V ≠ finiteLineWorld M → V ≠ twelvePointWorld →
  V ≠ projectiveWorld n → V ≠ quadricWorld m →
  Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space)
```

— "every off-world's honest analytification is connected-or-empty".  AUDIT
W4-I §1.1 named it as one of the three honest debts of the amended arm
((ii) connectedness — classical-unimplemented at arbitrary `V`); the
W4-D NOTES §8 named the per-world route (feed the path lemma
`GSTQuadricClassScaffold.lean:87-92` / the ambient mirror
`GSTProjectiveAnalyticConnectedness.lean:485-490` into the closure's
`hconn` slot at every world with constructed paths).  THIS MODULE IS THAT
STRIKE: the connectedness front, at ARBITRARY `V`, as a scaffold — every
route that discharges the pin is a THEOREM here, every surviving case is
named, and the wave-10 ambient construction (`GSTProjectiveAnalyticConnectedness`)
is EXTENDED off the ambient worlds.

## What is constructed (no gate input unless named)

* **§0 THE COLLAPSE ENGINE.**  The two generic lemmas the corpus keeps
  mirroring, now at every universe (the corpus's own mirrors are `Type`-0
  because their carriers are; the arbitrary-`V` pin needs the general
  universe — the restatement convention applied once, here, for everyone):
  the path-joinedness collapse (`subsingleton_zerothHomotopy_of_pathJoined`,
  verbatim body of the quadric/ambient twins), the emptiness collapse
  (`subsingleton_zerothHomotopy_of_isEmpty`, the W4-D
  `fiber_subsingleton_of_isEmpty_space` idiom at the space level), and the
  HUB LAW (`anchorJoinPath` + `pathJoined_of_anchor`): every point
  path-joined to a hub ⇒ every pair path-joined — the kernel-green
  `coneToHub` glue (`GSTQuadricPathJoined.lean:856-862`) generalized off the
  quadric.
* **§2 THE PATH ROUTE.**  `hconn_of_pathJoined` (any datum, any `V`) and
  `hconn_of_carrierPathJoined` (the honest unconditional product's raw
  carrier) — the W4-D §8 feed, LANDED at arbitrary `V`.  The carrier
  crossing is the corpus-green `mono_zero_of_pathJoined` seam
  (`GSTProjectiveAnalyticConnectedness.lean:501-508`: carrier `hpath` in,
  `ZerothHomotopy ↥A.space` out — the coe topology IS the honest pullback).
  Plus `hconn_of_anchor`: the hub-ward per-point scaffold composed into the
  pin.
* **§3 THE EMPTINESS ROUTE.**  `hconn_of_isEmpty` (any datum),
  `hconn_unconditional_of_isEmpty_carrier` (from an empty honest carrier
  through the points equivalence) — the "connected-or-EMPTY" leaf: the pin
  is FREE at every empty off-world (W4-D NOTES §3 item 3, now at the
  arbitrary product).
* **§4 THE AMBIENT-FULL EXTENSION — the strike's core.**  At ANY `V` whose
  cone image is bijective (`hfull : Function.Bijective (coneImage
  theProjectivePointsGate V)` — the closed immersion is an iso on complex
  points: the "projectively ambient-full" worlds), the honest carrier is
  homeomorphic to the ambient cone space and the pin is CONSTRUCTED:
  the chosen section of the cone image is continuous by the induced
  universal property (the `ambientConeEquiv_symm_continuous` body,
  `GSTProjectiveAnalyticConnectedness.lean:437-450`, mirrored), the wave-10
  cone paths (`coneSpaceJoinPath`) pull back along it (the
  `ambientJoinPath` body, `:456-466`, mirrored), the collapse closes the
  row.  NO scheme-level input: bijectivity is the one named gate.
* **§5 THE AMBIENT ROW RECOVERED.**  `coneImage_bijective_projectiveWorld`
  (the gate holds at every ambient world — the `rfl` receipt
  `coneImage_eq_ambientConeEquiv` plus `Equiv.bijective`),
  `hconn_projectiveWorld` (the extension instantiates: the pin at
  `projectiveWorld n'` for EVERY `n'`, not just a closure's fixed `n`), and
  `hconn_projectiveWorld_of_ambient` (the direct wave-10 feed — the landed
  row is the same construction, different door).
* **§6 THE FRONT ROW.**  `hconn_of_empty_or_pathJoined` — the two
  constructible routes in one statement: at any off-world where the honest
  carrier is empty OR path-joined, the pin holds.

## What survives (the named residue, stated without hedging)

At a NONEMPTY, non-ambient-full off-world with no constructed path family,
the pin is GAGA-grade classical content: the honest topology is the
subspace topology along the cone image (`GSTG0GateDischargeGAGA.lean:278-289`),
and path-joining inside a subspace of the path-joined cone space requires
the secant geometry of `V` — not in the corpus, not claimed here.  The
multi-component model worlds are EXCLUDED by the pin's own `≠`-chain and
discharged through their model data (the finite-point/line worlds carry
`π₀ = M+1`/`M` through their component machines), so the demand's shape is
forced, not lazy.  The disconnected-carrier SUPPLY frontier (π₀ ≥ 2,
`GSTWeightZeroUniversalDischarge.lean:28-32`) is a DIFFERENT row (G4-8):
this module never touches it.

## Engineering notes (CI repair points P1-P6)

The crossings are all corpus-green seams, each with its precedent cited at
the use site.  The designated CI repair points (P1-P6) are enumerated in
the module footer.  Zero placeholder tokens; the kernel verdict is the
arbiter; expected axiom receipt of every declaration:
`[propext, Classical.choice, Quot.sound]`.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTG0GateDischargeGAGA
open GSTProjectivePointsGate
open GSTProjectiveHodgeBigrading

namespace GSTHconnArbitrary

/-! ## §0 The collapse engine (universe-general mirrors of the corpus laws) -/

/-- **THE PATH-COMPONENT COLLAPSE, AT EVERY UNIVERSE.**  In a path-joined
space the path-component quotient is a subsingleton: every component is
`ZerothHomotopy.mk x` (`mk_surjective`), any two equal by `ZerothHomotopy.sound`.
Verbatim body of the kernel-checked twins
(`GSTQuadricClassScaffold.lean:87-92`,
`GSTProjectiveAnalyticConnectedness.lean:485-490`); the universe is
generalized because the arbitrary-`V` pin lives at the scheme's universe
(the corpus mirrors are `Type`-0 only because their carriers are). -/
theorem subsingleton_zerothHomotopy_of_pathJoined {X : Type u} [TopologicalSpace X]
    (hpath : ∀ x y : X, Path x y) : Subsingleton (ZerothHomotopy X) := ⟨by
  intro a b
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
  exact ZerothHomotopy.sound (hpath x y)⟩

/-- **THE EMPTINESS COLLAPSE.**  The path-component quotient of an empty
space is empty (every component comes from a point, `mk_surjective`),
hence subsingleton.  The W4-D `fiber_subsingleton_of_isEmpty_space`
interior (`GSTOffWorldWeightZero.lean:448-451`) lifted to the space itself:
the connected-or-EMPTY leaf of the pin. -/
theorem subsingleton_zerothHomotopy_of_isEmpty {X : Type u} [TopologicalSpace X]
    [IsEmpty X] : Subsingleton (ZerothHomotopy X) := by
  haveI hempty : IsEmpty (ZerothHomotopy X) :=
    ⟨fun z => by
      obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective z
      exact isEmptyElim x⟩
  exact ⟨fun a b => isEmptyElim a⟩

/-- **THE HUB GLUE.**  Every point path-joined to the hub ⇒ every pair
path-joined: the outgoing path of `x` composed with the reversed outgoing
path of `y`.  The kernel-green `coneToHub` glue
(`GSTQuadricPathJoined.lean:862`, `Path.trans`/`Path.symm`) generalized
off the quadric — the anchor scaffold every per-point chart battle feeds. -/
noncomputable def anchorJoinPath {X : Type u} [TopologicalSpace X] (a₀ : X)
    (h : ∀ x : X, Nonempty (Path x a₀)) : ∀ x y : X, Path x y :=
  fun x y => ((h x).some).trans ((h y).some).symm

/-- **THE HUB LAW, PROPOSITIONAL FORM.**  The `Nonempty (Path x y)`
wrapper of the hub glue (the `c0_ambient_connectedness_row` packaging
idiom, `GSTProjectiveAnalyticConnectedness.lean:587-591`). -/
theorem pathJoined_of_anchor {X : Type u} [TopologicalSpace X] (a₀ : X)
    (h : ∀ x : X, Nonempty (Path x a₀)) :
    ∀ x y : X, Nonempty (Path x y) :=
  fun x y => ⟨anchorJoinPath a₀ h x y⟩

/-! ## §1 The honest carrier at the unconditional product -/

/-- **CARRIER RECEIPT.**  The unconditional product's space IS the raw
honest carrier (the `analytificationSpace_coe` `rfl`,
`GSTG0GateDischargeGAGA.lean:302-305`, through the two structure
projections of `g0A_analytification_unconditional` — the W4-D
`offWorldDatumAugmented_analytification_eq` seam shape). -/
theorem unconditional_space_carrier (V : SmoothProjectiveComplexScheme) :
    ↥(g0A_analytification_unconditional V).space = ComplexPoint V :=
  rfl

/-- **THE HONEST TOPOLOGY AS A CARRIER-LEVEL INSTANCE.**  The wave-8
pullback topology, registered on the raw carrier so the rows elaborate at
the honest topology directly — the ambient module's `ambientCarrierTopology`
idiom (`GSTProjectiveAnalyticConnectedness.lean:391-393`), at arbitrary
`V`. -/
local instance honestCarrierTopology (V : SmoothProjectiveComplexScheme) :
    TopologicalSpace (ComplexPoint V) :=
  honestTopology theProjectivePointsGate V

/-! ## §2 The path route (the pin's discharge at any path-joined world) -/

/-- **THE PATH ROUTE, ANY DATUM.**  Path-joinedness of ANY analytification's
space collapses its component quotient.  The generic row the W4-D §8
per-world route feeds; the quadric orbit-law lane's `P4` melt precedent
(`GSTQuadricOrbitLawResidue.lean:1021-1025`) consumes exactly this shape of
`hpath`. -/
theorem hconn_of_pathJoined {V : SmoothProjectiveComplexScheme}
    (A : AnalytificationData V)
    (hpath : ∀ x y : ↥A.space, Path x y) :
    Subsingleton (ZerothHomotopy ↥A.space) :=
  subsingleton_zerothHomotopy_of_pathJoined hpath

/-- **THE PATH ROUTE AT THE UNCONDITIONAL PRODUCT.**  Paths on the RAW
honest carrier collapse the component quotient of `g0A`'s space — the pin's
exact type, at arbitrary `V`, from the wave-8 pullback carrier.  The
crossing is the corpus-green `mono_zero_of_pathJoined` seam
(`GSTProjectiveAnalyticConnectedness.lean:501-508`): the space's coe
topology IS the honest pullback, definitionally. -/
theorem hconn_of_carrierPathJoined (V : SmoothProjectiveComplexScheme)
    (hpath : ∀ x y : ComplexPoint V, Path x y) :
    Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) :=
  subsingleton_zerothHomotopy_of_pathJoined hpath

/-- **THE ANCHOR ROUTE AT THE PRODUCT.**  The per-point hub scaffold
composed into the pin: at any world whose every honest point is path-joined
to a hub, the connectedness pin holds.  This is the reduction the per-chart
battles discharge — each chart contributes its anchor paths, the pin
closes. -/
theorem hconn_of_anchor (V : SmoothProjectiveComplexScheme) (a₀ : ComplexPoint V)
    (h : ∀ x : ComplexPoint V, Nonempty (Path x a₀)) :
    Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) :=
  hconn_of_carrierPathJoined V (anchorJoinPath a₀ h)

/-! ## §3 The emptiness route (the pin's free leaf) -/

/-- **THE EMPTINESS ROUTE, ANY DATUM.**  An empty honest carrier collapses
its own component quotient. -/
theorem hconn_of_isEmpty {V : SmoothProjectiveComplexScheme}
    (A : AnalytificationData V) [IsEmpty ↥A.space] :
    Subsingleton (ZerothHomotopy ↥A.space) :=
  subsingleton_zerothHomotopy_of_isEmpty

/-- **THE EMPTINESS ROUTE AT THE PRODUCT** (instance form). -/
theorem hconn_unconditional_of_isEmpty (V : SmoothProjectiveComplexScheme)
    [IsEmpty ↥(g0A_analytification_unconditional V).space] :
    Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) :=
  subsingleton_zerothHomotopy_of_isEmpty

/-- **THE EMPTINESS ROUTE AT THE PRODUCT, CARRIER FORM.**  An empty honest
carrier empties the analytification through the points equivalence — no
instance gymnastics owed by the caller.  The pin is FREE at every empty
off-world (W4-D NOTES §3 item 3). -/
theorem hconn_unconditional_of_isEmpty_carrier (V : SmoothProjectiveComplexScheme)
    (h : IsEmpty (ComplexPoint V)) :
    Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) := by
  haveI hcarrier : IsEmpty (ComplexPoint V) := h
  haveI hspace : IsEmpty ↥(g0A_analytification_unconditional V).space :=
    ⟨fun s => isEmptyElim
      ((g0A_analytification_unconditional V).pointsEquiv.symm s)⟩
  exact subsingleton_zerothHomotopy_of_isEmpty

/-! ## §4 The ambient-full extension — the wave-10 row extended off ℙⁿ -/

/-- **THE CONE-IMAGE SECTION.**  The chosen right inverse of the cone
image: every ambient cone line is realized by a chosen honest point.  The
`Classical.choose`-backed data idiom of the corpus's joinedness
constructions (`GSTProjectiveAnalyticConnectedness.lean:353,378`). -/
noncomputable def coneImageSection (V : SmoothProjectiveComplexScheme)
    (hsurj : Function.Surjective (coneImage theProjectivePointsGate V)) :
    projectiveConeSpace V.projective.n → ComplexPoint V :=
  fun z => Classical.choose (hsurj z)

/-- **RECEIPT: the section realizes every line.** -/
theorem coneImageSection_image (V : SmoothProjectiveComplexScheme)
    (hsurj : Function.Surjective (coneImage theProjectivePointsGate V))
    (z : projectiveConeSpace V.projective.n) :
    coneImage theProjectivePointsGate V (coneImageSection V hsurj z) = z :=
  Classical.choose_spec (hsurj z)

/-- **RECEIPT: the section is a left inverse on the carrier.**  At a
bijective cone image, every honest point is the chosen representative of
its own line (injectivity cancels the image equation). -/
theorem coneImageSection_preimage (V : SmoothProjectiveComplexScheme)
    (hfull : Function.Bijective (coneImage theProjectivePointsGate V))
    (x : ComplexPoint V) :
    coneImageSection V hfull.2 (coneImage theProjectivePointsGate V x) = x :=
  hfull.1 (coneImageSection_image V hfull.2 (coneImage theProjectivePointsGate V x))

/-- **THE SECTION IS CONTINUOUS — the induced universal property.**  The
honest topology is the pullback along the cone image
(`GSTG0GateDischargeGAGA.lean:278-289`), and composing the section with the
cone image is the identity (the section realizes every line): the
`ambientConeEquiv_symm_continuous` body
(`GSTProjectiveAnalyticConnectedness.lean:437-450`) mirrored at the
arbitrary carrier. -/
theorem coneImageSection_continuous (V : SmoothProjectiveComplexScheme)
    (hsurj : Function.Surjective (coneImage theProjectivePointsGate V)) :
    Continuous (fun z : projectiveConeSpace V.projective.n =>
      coneImageSection V hsurj z) := by
  apply continuous_induced_rng.mpr
  change Continuous ((coneImage theProjectivePointsGate V) ∘
    (fun z : projectiveConeSpace V.projective.n => coneImageSection V hsurj z))
  have hid : ((coneImage theProjectivePointsGate V) ∘
      (fun z : projectiveConeSpace V.projective.n => coneImageSection V hsurj z))
      = id := by
    funext z
    exact coneImageSection_image V hsurj z
  rw [hid]
  exact continuous_id

/-- **THE AMBIENT-FULL JOINEDNESS, CONSTRUCTED.**  At any `V` whose cone
image is bijective — the closed projective immersion is an iso on complex
points — every two honest points are path-joined: the wave-10 cone paths
(`coneSpaceJoinPath`, `GSTProjectiveAnalyticConnectedness.lean:357-361`)
pull back along the continuous section, and the section is a left inverse
on the carrier.  The `ambientJoinPath` body (`:456-466`) mirrored, with the
ambient equivalence replaced by the bijective cone image.  THE EXTENSION:
the wave-10 row is this construction at the one world where bijectivity
holds by the `rfl` gate receipt. -/
noncomputable def ambientFullJoinPath (V : SmoothProjectiveComplexScheme)
    (hfull : Function.Bijective (coneImage theProjectivePointsGate V)) :
    ∀ x y : ComplexPoint V, Path x y := by
  have hcont := coneImageSection_continuous V hfull.2
  intro x y
  have hmap := (GSTProjectiveAnalyticConnectedness.coneSpaceJoinPath
    V.projective.n (coneImage theProjectivePointsGate V x)
    (coneImage theProjectivePointsGate V y)).map hcont
  rw [coneImageSection_preimage V hfull x,
    coneImageSection_preimage V hfull y] at hmap
  exact hmap

/-- **THE AMBIENT-FULL ROW OF THE PIN.**  At every projectively
ambient-full world the connectedness pin is CONSTRUCTED from the wave-10
cone paths — no scheme-level input beyond the named bijectivity gate. -/
theorem hconn_of_coneImage_bijective (V : SmoothProjectiveComplexScheme)
    (hfull : Function.Bijective (coneImage theProjectivePointsGate V)) :
    Subsingleton (ZerothHomotopy ↥(g0A_analytification_unconditional V).space) :=
  hconn_of_carrierPathJoined V (ambientFullJoinPath V hfull)

/-! ## §5 The ambient row recovered (the extension's receipts) -/

/-- **THE GATE HOLDS AT EVERY AMBIENT WORLD.**  The cone image at
`projectiveWorld n` IS the ambient cone equivalence (the `rfl` receipt
`coneImage_eq_ambientConeEquiv`, `GSTProjectiveAnalyticConnectedness.
lean:415-417`), and equivalences are bijections. -/
theorem coneImage_bijective_projectiveWorld (n : ℕ) :
    Function.Bijective (coneImage theProjectivePointsGate (projectiveWorld n)) := by
  rw [GSTProjectiveAnalyticConnectedness.coneImage_eq_ambientConeEquiv n]
  exact Equiv.bijective (GSTProjectiveAnalyticConnectedness.ambientConeEquiv n)

/-- **THE PIN AT EVERY AMBIENT WORLD, VIA THE EXTENSION.**  The
ambient-full row instantiates at every `projectiveWorld n'` — the
off-world quantifier of a closure with a FIXED `n` still meets
`projectiveWorld n'` at every `n' ≠ n`, and this row discharges it there.
The wave-10 landing (`ambientJoinPath`) is recovered as the bijectivity
gate's instance. -/
theorem hconn_projectiveWorld (n : ℕ) :
    Subsingleton (ZerothHomotopy
      ↥(g0A_analytification_unconditional (projectiveWorld n)).space) :=
  hconn_of_coneImage_bijective _ (coneImage_bijective_projectiveWorld n)

/-- **THE PIN AT EVERY AMBIENT WORLD, DIRECT FEED.**  The wave-10
constructed path family consumed as-is — the landed row is the same
theorem by a different door (the two routes coincide; the receipts are the
point). -/
theorem hconn_projectiveWorld_of_ambient (n : ℕ) :
    Subsingleton (ZerothHomotopy
      ↥(g0A_analytification_unconditional (projectiveWorld n)).space) :=
  hconn_of_carrierPathJoined _
    (GSTProjectiveAnalyticConnectedness.ambientJoinPath n)

/-! ## §6 The front row (the two constructible routes, one statement) -/

/-- **THE FRONT ROW.**  At any world whose honest carrier is EMPTY or
path-joined, the connectedness pin holds — the constructible coverage of
the R-OFF(0) residue in one theorem, at arbitrary `V`.  The surviving
frontier (connected, nonempty, non-ambient-full, no constructed paths) is
named in the module header: GAGA-grade, not claimed. -/
theorem hconn_of_empty_or_pathJoined (V : SmoothProjectiveComplexScheme)
    (h : IsEmpty (ComplexPoint V) ∨
      ∀ x y : ↥(g0A_analytification_unconditional V).space, Nonempty (Path x y)) :
    Subsingleton (ZerothHomotopy
      ↥(g0A_analytification_unconditional V).space) := by
  rcases h with hempty | hpath
  · exact hconn_unconditional_of_isEmpty_carrier V hempty
  · exact subsingleton_zerothHomotopy_of_pathJoined
      (fun x y => Classical.choice (hpath x y))

/-! ## Receipts (the kernel verdict is the arbiter) -/

#check subsingleton_zerothHomotopy_of_pathJoined
#check subsingleton_zerothHomotopy_of_isEmpty
#check anchorJoinPath
#check pathJoined_of_anchor
#check unconditional_space_carrier
#check hconn_of_pathJoined
#check hconn_of_carrierPathJoined
#check hconn_of_anchor
#check hconn_of_isEmpty
#check hconn_unconditional_of_isEmpty
#check hconn_unconditional_of_isEmpty_carrier
#check coneImageSection
#check coneImageSection_image
#check coneImageSection_preimage
#check coneImageSection_continuous
#check ambientFullJoinPath
#check hconn_of_coneImage_bijective
#check coneImage_bijective_projectiveWorld
#check hconn_projectiveWorld
#check hconn_projectiveWorld_of_ambient
#check hconn_of_empty_or_pathJoined

#print axioms subsingleton_zerothHomotopy_of_pathJoined
#print axioms subsingleton_zerothHomotopy_of_isEmpty
#print axioms anchorJoinPath
#print axioms pathJoined_of_anchor
#print axioms unconditional_space_carrier
#print axioms hconn_of_pathJoined
#print axioms hconn_of_carrierPathJoined
#print axioms hconn_of_anchor
#print axioms hconn_of_isEmpty
#print axioms hconn_unconditional_of_isEmpty
#print axioms hconn_unconditional_of_isEmpty_carrier
#print axioms coneImageSection
#print axioms coneImageSection_image
#print axioms coneImageSection_preimage
#print axioms coneImageSection_continuous
#print axioms ambientFullJoinPath
#print axioms hconn_of_coneImage_bijective
#print axioms coneImage_bijective_projectiveWorld
#print axioms hconn_projectiveWorld
#print axioms hconn_projectiveWorld_of_ambient
#print axioms hconn_of_empty_or_pathJoined

end GSTHconnArbitrary

end -- noncomputable section

/-!
MODULE STATUS (Swarm-25, Group 4, task G4-7 — hconn at arbitrary off-worlds).
Zero placeholder tokens, zero kernel-bridging tactics, zero new axioms;
expected axiom set of every receipt above: `[propext, Classical.choice,
Quot.sound]` (the `Classical.choose`-backed section and hub data carry the
standard axiom triple of every CI-green joinedness module in this campaign).

DESIGNATED CI REPAIR POINTS:
* **P1 (universe generalization)** — the §0 mirrors are stated at
  `Type u`.  If the pinned vintage's `ZerothHomotopy` API is `Type`-locked,
  restate the three §0 declarations at `Type` and stamp the arbitrary-`V`
  rows universe-0 (every world the corpus constructs is universe-0; the
  `hconn` pin's own statement then inherits the same stamp — no mathematical
  content is lost, the audit trail is the W4-D module's own universe story).
* **P2 (the carrier crossing)** — `hconn_of_carrierPathJoined` crosses the
  raw carrier into `↥(g0A V).space` by defeq (the corpus-green
  `mono_zero_of_pathJoined` seam, `GSTProjectiveAnalyticConnectedness.lean:
  501-508`).  If the elaborator refuses the coe-instance defeq, melt with
  `@subsingleton_zerothHomotopy_of_pathJoined (ComplexPoint V)
  (honestCarrierTopology V) hpath` against the goal (both are defeq to the
  stated type by `unconditional_space_carrier` + the `analytificationSpace_coe`
  `rfl`), or transport through the carrier receipt with `▸`.
* **P3 (the cross-module instance crossing)** —
  `hconn_projectiveWorld_of_ambient` feeds `ambientJoinPath n` (whose
  statement carries the ambient module's `ambientCarrierTopology n` local
  instance) into `hconn_of_carrierPathJoined` (whose instance is
  `honestCarrierTopology`); both delta-reduce to
  `honestTopology theProjectivePointsGate (projectiveWorld n)`.  Same melt
  as P2 if the elaborator refuses.
* **P4 (the pull-back `rw`)** — `ambientFullJoinPath` mirrors the
  `ambientJoinPath` body's `rw [h1, h2] at hmap` (`:461-465`) exactly.  If
  the beta-redex in `Path.map`'s endpoints blocks the `rw`, restate
  `coneImageSection_continuous` as `Continuous (coneImageSection V hsurj)`
  (eta-expansion; `Path.map` then takes the section unapplied), or precede
  the `rw` with `simp only []` for the beta melt.
* **P5 (the induced-continuity `change`)** —
  `coneImageSection_continuous` mirrors the
  `ambientConeEquiv_symm_continuous` body (`:437-450`) including the
  `change`.  If the `change` misses, drop it (feed the composition spelled
  through `Function.comp` directly), and as a last resort use the ambient
  module's repair-round-7 pattern: the fully-ascribed `@Continuous` `have`
  (`:374-377`) so every instance is spelled.
* **P6 (the `Bijective` projections)** — `hfull.1`/`hfull.2` ride the pin's
  `Function.Bijective := Injective ∧ Surjective` delta.  If the vintage
  objects, replace with `Function.Bijective.injective hfull` /
  `Function.Bijective.surjective hfull` (or `And.left`/`And.right` after
  `obtain ⟨hinj, hsurj⟩ := hfull`).

REGISTRATION (CI-only law — REGISTRATION-RECIPE §4; the integrator's):
drop FLAT at the repo root, append `"GSTHconnArbitrary"` to the
`GSTHodgeProofSpineLib` roots (the list carrying `"GSTOffWorldWeightZero"`)
AND to `GSTSourceConstructionLib` + its workflow trigger list (the
precedented double registration), `git add` the module FIRST, regenerate
the inventory, both gates, ONE commit, ONE push, read `Built
GSTHconnArbitrary` in `gst-proof-spine.log`.  IMPORT CONE: exactly the
wave-10 ambient connectedness module's cone (`Mathlib`,
`GSTGeometricRealizationStage2F`, `GSTG0GateDischargeGAGA`,
`GSTProjectivePointsGate`, `GSTProjectiveHodgeBigrading`,
`GSTComponentCohomologyZero` via the imported ambient module) — no
`GSTModelWorldClosure`, no `GSTOffWorldWeightZero`, no finite-line/twelve-point
modules: the pin's consumers stay in THEIR modules and instantiate this
root.  This module lands as a spine-lib ROOT and must NEVER be imported by
an ACTIVE/DIAGNOSTICS lane entry (the standing T1 law).
-/
