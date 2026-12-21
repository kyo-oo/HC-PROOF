import Mathlib
import GSTQuadricRulingAction
import GSTQuadricRulingPointSwap
import GSTQuadricSeeds
import GSTArbitraryChargeLayer
import GSTCancellerAntisymmetry

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# R4-QAD-1 — THE QUADRIC CHARGE-ANTISYMMETRY DISCHARGE

The constructed algebra (`GSTCancellerAntisymmetry.lean`: `ChargeAntisymmetry`,
`canceller_pair_uncharged`) instantiated at the constructed geometry: the quadric
world `quadricWorld m` (`GSTQuadricWorld.lean:121`) and its ruling involution
`quadricRulingInvolution m` (`GSTQuadricRulingInvolution.lean:427`).

1. THE SETUP. The involution preserves coheight (`quadricRulingInvolution_coheight`,
   `GSTQuadricRulingAction.lean:142`) and squares to the identity on points
   (`quadricRulingInvolution_apply_apply`, `:95`); so it permutes the codimension-`p`
   carriers `CodimensionPoint (quadricWorld m).X p` (`quadricCarrierSwap`) and lifts
   to the integral lattice `IntegralCycleGroup (quadricWorld m) p` as
   `Finsupp.mapDomain.addMonoidHom` (`quadricLatticeSwap` — the corpus's Finsupp-lift
   discipline of `Finsupp.mapRange.addMonoidHom` in `GSTArbitraryWorldExactness.red`).
   Laws: the involution law, the coordinate law, read preservation (`quadricRead_swap`:
   on the mod-`ell` read the swap permutes carrier coordinates), and the ruling swap
   on the lattice (`quadricLatticeSwap_seedA`: `σ seedA = seedB`; `quadricLatticeSwap_ne_id`),
   from the corpus's ruling point swap `quadricRulingInvolution_pointA`
   (`GSTQuadricRulingPointSwap.lean:177`) under the corpus's own gate `QuadricRulingLattice m`.
2. THE CHARGE. Abstract, through the sibling `ChargeLayer` interface
   (`GSTArbitraryChargeLayer.lean`; no `GSTBocksteinLayer` exists in the corpus).
3. THE ANTISYMMETRY. The corpus's only constructed charge at the quadric is the
   weight-zero Bockstein `delta = 0` (`weightZeroChargeLayer`); both sides are zero
   (`quadric_antisymmetry_of_vanishing`, `quadricChargeAntisymmetry_weightZero`).
4. THE CANCELLER PAIR. `x + σ x` is uncharged (`quadric_canceller_pair_uncharged`).
5. THE HONEST REMAINING STEP. The corpus has NO nonzero charge map at the quadric
   (`GSTQuadricCarrierGrowth.lean` defines only the counting function
   `quadricChargeFreeRank`; the positive-weight Bockstein is the named open frontier
   `PositiveWeightChargeCondition`).  For a genuine charge the single missing input
   is the carrier-level swap law `QuadricCarrierSwapChargeLaw`;
   `chargeAntisymmetry_of_carrierSwapLaw` upgrades it to the full antisymmetry.

Honesty ledger: every statement is proved unconditionally (the seed-swap law and the
nontriviality additionally consume the corpus's own `QuadricRulingLattice m` gate, as
hypotheses).  No `sorry`, no new axioms, no `native_decide`.  Repo law: no local
Lean — the GitHub CI lane owns the kernel check.  Mathlib (v4.33.0-rc2) names
grep-verified in /tmp/mathlib-rc2/full (sources fetched at the pin `51e6992`):
`Finsupp.mapDomain.addMonoidHom` (`Data/Finsupp/Basic.lean:345`),
`mapDomain.addMonoidHom_comp` (`:354`), `mapDomain.addMonoidHom_comp_mapRange` (`:452`),
`mapDomain_apply` (`:272`), `mapDomain_id` (`:295`), `mapDomain_comp` (`:298`),
`mapDomain_single` (`:309`), `mapRange.addMonoidHom` (`Algebra/Group/Finsupp.lean:372`),
`induction_linear` (`:279`), `single_eq_same` / `single_eq_of_ne`
(`Data/Finsupp/Single.lean:76,80`), `AddMonoidHom.zero_apply`
(`Algebra/Group/Hom/Defs.lean:1020`, simp), `DFunLike.congr_fun` (usage
`Data/Finsupp/Basic.lean:464`), `Int.castAddHom` (`Data/Int/Cast/Lemmas.lean`).

## CORRECTION STAMP (Wave-29 repair row R9-R08 — the 8-error kernel discharge)

Run 323 (`0e53bfd`) killed this module with EIGHT kernel errors in two root-cause
families (strike-drops/R9-REPAIR-DOSSIER.md; the run-323 error dump).  The repairs
freeze the statement CONTENT (no quantifier, gate, or strength change anywhere);
they fix TYPE-LEVEL CARRIERS and one NOTATION PARSE:

1. THE CARRIER FAMILY (:167:6, :174:56).  The weight-zero layer's `delta` acts
   on the mod-`ell` READ SPACE `CodimensionPoint (quadricWorld m).X 0 →₀ ZMod ell`
   (`GSTArbitraryChargeLayer.lean:168-170`), never on the integral lattice
   `QuadricLattice m 0 = IntegralCycleGroup (quadricWorld m) 0 =
   CodimensionPoint … 0 →₀ ℤ` (`GSTIntegralCycleGroup.lean:96-98`), so pairing it
   with the LATTICE swap is ill-typed.  Respelled: `σ` is the ruling swap ON THE
   READ SPACE — `Finsupp.mapDomain.addMonoidHom (quadricCarrierSwap m 0)`, the
   very hom `quadricRead_swap` (:117-122, 0e53bfd-green) permutes — and the
   canceller pair's `x` lives on the charge's own carrier.  This is the
   kernel-green off-world twin's shape (`offWorld_zeroCharge_antisymmetric`,
   `GSTOffWorldPositiveWeightCharge.lean:291-300`: `ChargeAntisymmetry σ
   (0 : … →₀ ZMod ell) →+ T)` at the read space) and makes §3 the weight-zero
   instance of §5's frame (same `σ`, same Λ).  Proof lines untouched.
2. THE PARSE FAMILY (:190:10, :190:66, :197:81).  The binder
   `CodimensionPoint (quadricWorld m).X p →₀ ZMod ell →+ T` parses as a FINSUPP
   OF HOMOMORPHISMS `… →₀ (ZMod ell →+ T)` (`→+` binds tighter than `→₀`; run
   323's own error text shows `delta` coerced as an indexed function).  Respelled
   with the corpus's universal paren idiom
   `(CodimensionPoint (quadricWorld m).X p →₀ ZMod ell) →+ T`
   (`GSTArbitraryWorldExactness.lean:281/:296`, `GSTArbitraryChargeLayer.lean:200`,
   `GSTOffWorldPositiveWeightCharge.lean:225/:334`, `GSTCorpusCorrections.lean:330/:360`).
3. THE CASCADES (:175:32, :213:14, :215:14) died with 1–2.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open TopologicalSpace
open GSTQuadricWorld GSTQuadricRulingInvolution GSTQuadricRulingAction
open GSTQuadricRulingPointSwap GSTQuadricSeeds
open GSTNativeCodimensionCyclePresentation GSTIntegralCycleGroup
open GSTArbitraryWorldExactness GSTArbitraryChargeLayer

-- The points' order is the SPECIALIZATION order (corpus discipline, `GSTQuadricSeeds.lean:436`).
attribute [local instance] specializationOrder

namespace GSTQuadricAntisymmetryDischarge

/-- The integral `p`-cycle lattice of the quadric world (`IntegralCycleGroup`). -/
abbrev QuadricLattice (m p : ℕ) := IntegralCycleGroup (quadricWorld m) p

/-! ## §1 The setup: the involution on the lattice -/

/-- **THE CARRIER SWAP** — the ruling involution on the codimension-`p` carriers. -/
def quadricCarrierSwap (m p : ℕ) (c : CodimensionPoint (quadricWorld m).X p) :
    CodimensionPoint (quadricWorld m).X p :=
  ⟨(quadricRulingInvolution m).hom c.1, by
    rw [quadricRulingInvolution_coheight m c.1]; exact c.2⟩

/-- The carrier swap squares to the identity (the point-level square law). -/
theorem quadricCarrierSwap_sq (m p : ℕ) (c : CodimensionPoint (quadricWorld m).X p) :
    quadricCarrierSwap m p (quadricCarrierSwap m p c) = c :=
  Subtype.ext (quadricRulingInvolution_apply_apply m c.1)

theorem quadricCarrierSwap_injective (m p : ℕ) : Function.Injective (quadricCarrierSwap m p) := by
  intro a b h
  rw [← quadricCarrierSwap_sq m p a, ← quadricCarrierSwap_sq m p b, h]

/-- **σ — THE LATTICE LIFT**: the involution on the integral cycle lattice. -/
noncomputable def quadricLatticeSwap (m p : ℕ) : QuadricLattice m p →+ QuadricLattice m p :=
  Finsupp.mapDomain.addMonoidHom (quadricCarrierSwap m p)

/-- **THE INVOLUTION LAW** on the lattice: `σ (σ a) = a`. -/
theorem quadricLatticeSwap_sq (m p : ℕ) (a : QuadricLattice m p) :
    quadricLatticeSwap m p (quadricLatticeSwap m p a) = a := by
  have hff : quadricCarrierSwap m p ∘ quadricCarrierSwap m p = id :=
    funext (quadricCarrierSwap_sq m p)
  show Finsupp.mapDomain (quadricCarrierSwap m p) (Finsupp.mapDomain (quadricCarrierSwap m p) a) = a
  rw [← Finsupp.mapDomain_comp, hff, Finsupp.mapDomain_id]

/-- **THE COORDINATE LAW**: σ permutes the carrier coordinates. -/
theorem quadricLatticeSwap_apply (m p : ℕ) (a : QuadricLattice m p)
    (c : CodimensionPoint (quadricWorld m).X p) :
    quadricLatticeSwap m p a c = a (quadricCarrierSwap m p c) := by
  have h := Finsupp.mapDomain_apply (quadricCarrierSwap_injective m p) a
    (quadricCarrierSwap m p c)
  rw [quadricCarrierSwap_sq] at h
  exact h

/-- **READ PRESERVATION**: on the mod-`ell` read the swap permutes carrier coordinates. -/
theorem quadricRead_swap (m p ell : ℕ) (a : QuadricLattice m p) :
    red (quadricWorld m) p ell (quadricLatticeSwap m p a) =
      Finsupp.mapDomain.addMonoidHom (quadricCarrierSwap m p)
        (red (quadricWorld m) p ell a) :=
  (DFunLike.congr_fun (Finsupp.mapDomain.addMonoidHom_comp_mapRange (quadricCarrierSwap m p)
    (Int.castAddHom (ZMod ell))) a).symm

/-! ## §2 The ruling swap on the lattice (nontriviality, under the corpus gate) -/

/-- The corpus's ruling point swap at the carrier level (under the ruling-lattice gate). -/
theorem quadricCarrierSwap_pointA (m : ℕ) (h : QuadricRulingLattice m) :
    quadricCarrierSwap m m (⟨quadricRulingPointA m, h.1⟩ : CodimensionPoint (quadricWorld m).X m) =
      ⟨quadricRulingPointB m, h.2⟩ :=
  Subtype.ext (quadricRulingInvolution_pointA m)

/-- **THE RULING SWAP ON THE LATTICE**: `σ seedA = seedB`. -/
theorem quadricLatticeSwap_seedA (m : ℕ) (h : QuadricRulingLattice m) :
    quadricLatticeSwap m m
        (Finsupp.single (⟨quadricRulingPointA m, h.1⟩ : CodimensionPoint (quadricWorld m).X m) 1) =
      Finsupp.single (⟨quadricRulingPointB m, h.2⟩ : CodimensionPoint (quadricWorld m).X m) 1 := by
  show Finsupp.mapDomain _ (Finsupp.single _ 1) = _
  rw [Finsupp.mapDomain_single, quadricCarrierSwap_pointA m h]

/-- **σ IS NOT THE IDENTITY** (under the gate): it moves seedA to the distinct seedB. -/
theorem quadricLatticeSwap_ne_id (m : ℕ) (h : QuadricRulingLattice m) :
    quadricLatticeSwap m m ≠ AddMonoidHom.id (QuadricLattice m m) := by
  intro hid
  have hne : (⟨quadricRulingPointA m, h.1⟩ : CodimensionPoint (quadricWorld m).X m) ≠
      ⟨quadricRulingPointB m, h.2⟩ := fun heq =>
    quadricRulingPointA_ne_quadricRulingPointB m (congrArg Subtype.val heq)
  have h2 : quadricLatticeSwap m m
      (Finsupp.single (⟨quadricRulingPointA m, h.1⟩ : CodimensionPoint (quadricWorld m).X m) 1) =
      Finsupp.single (⟨quadricRulingPointA m, h.1⟩ : CodimensionPoint (quadricWorld m).X m) 1 :=
    DFunLike.congr_fun hid _
  rw [quadricLatticeSwap_seedA m h] at h2
  have h3 := congrArg (fun v : QuadricLattice m m => v ⟨quadricRulingPointA m, h.1⟩) h2
  rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same] at h3
  exact absurd h3.symm one_ne_zero

/-! ## §3 The antisymmetry at the quadric: the vanishing route -/

/-- **THE VANISHING ROUTE**: a vanishing charge is antisymmetric — `0 = -0`. -/
theorem quadric_antisymmetry_of_vanishing {Λ T : Type} [AddCommGroup Λ] [AddCommGroup T]
    (σ : Λ →+ Λ) (delta : Λ →+ T) (h : delta = 0) : ChargeAntisymmetry σ delta := by
  intro x
  rw [h, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, neg_zero]

/-- **THE ANTISYMMETRY AT THE QUADRIC (weight zero)** — the corpus's `delta = 0`
layer, `σ` the ruling swap ON THE READ SPACE (the mapDomain lift whose permutation
is §1's `quadricRead_swap`): the vanishing route, `0 = -0`. -/
theorem quadricChargeAntisymmetry_weightZero (m ell : ℕ) :
    ChargeAntisymmetry (Finsupp.mapDomain.addMonoidHom (quadricCarrierSwap m 0))
      (weightZeroChargeLayer (quadricWorld m) ell).delta :=
  quadric_antisymmetry_of_vanishing _ _ rfl

/-! ## §4 The canceller pair at the quadric -/

/-- **THE CANCELLER PAIR IS UNCHARGED** at the quadric world's weight-zero read
space: `delta (x + σ x) = 0`, the pair `x + σ x` on the charge's own carrier
(the abstract twin's `Λ`; `σ` the read-space ruling swap). -/
theorem quadric_canceller_pair_uncharged (m ell : ℕ)
    (x : CodimensionPoint (quadricWorld m).X 0 →₀ ZMod ell) :
    (weightZeroChargeLayer (quadricWorld m) ell).delta
      (x + Finsupp.mapDomain.addMonoidHom (quadricCarrierSwap m 0) x) = 0 :=
  canceller_pair_uncharged _ _ (quadricChargeAntisymmetry_weightZero m ell) x

/-- The canceller pair at any weight, under any vanishing charge. -/
theorem quadric_canceller_pair_of_vanishing (m p : ℕ) {T : Type} [AddCommGroup T]
    (delta : QuadricLattice m p →+ T) (h : delta = 0) (x : QuadricLattice m p) :
    delta (x + quadricLatticeSwap m p x) = 0 :=
  canceller_pair_uncharged _ _ (quadric_antisymmetry_of_vanishing _ _ h) x

/-! ## §5 The honest remaining step: the carrier-level swap law for a genuine charge -/

/-- **THE MISSING CARRIER-SWAP LAW** for a genuine charge on the mod-`ell` read space
(swapping a carrier negates its charge, with multiplicity).  NOT proved in the corpus. -/
def QuadricCarrierSwapChargeLaw (m p ell : ℕ) {T : Type} [AddCommGroup T]
    (delta : (CodimensionPoint (quadricWorld m).X p →₀ ZMod ell) →+ T) : Prop :=
  ∀ (c : CodimensionPoint (quadricWorld m).X p) (n : ZMod ell),
    delta (Finsupp.single (quadricCarrierSwap m p c) n) = - delta (Finsupp.single c n)

/-- **THE UPGRADE**: the carrier-level swap law alone IS the full antisymmetry on
the read space (`Finsupp.induction_linear`: zero, add, single). -/
theorem chargeAntisymmetry_of_carrierSwapLaw (m p ell : ℕ) {T : Type} [AddCommGroup T]
    (delta : (CodimensionPoint (quadricWorld m).X p →₀ ZMod ell) →+ T)
    (h : QuadricCarrierSwapChargeLaw m p ell delta) :
    ChargeAntisymmetry (Finsupp.mapDomain.addMonoidHom (quadricCarrierSwap m p)) delta := by
  intro b
  induction b using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]; abel
  | single c n =>
    show delta (Finsupp.mapDomain (quadricCarrierSwap m p) (Finsupp.single c n)) = _
    rw [Finsupp.mapDomain_single]
    exact h c n

/-! ## Receipts (`#print axioms`: the standard Mathlib triad, no `sorryAx`) -/

#print axioms quadricLatticeSwap_sq
#print axioms quadricRead_swap
#print axioms quadricLatticeSwap_seedA
#print axioms quadricLatticeSwap_ne_id
#print axioms quadricChargeAntisymmetry_weightZero
#print axioms quadric_canceller_pair_uncharged
#print axioms chargeAntisymmetry_of_carrierSwapLaw

end GSTQuadricAntisymmetryDischarge

end -- noncomputable section
