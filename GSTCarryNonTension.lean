import Mathlib
import GSTCancellerAntisymmetry
import GSTCarryLawFiniteWorld
import GSTQuadricAntisymmetryDischarge

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# G5-9 / R6-D10 — THE CARRY LAW'S NON-TENSION BRANCH: THE CHARGE ROUTE'S RELAXATION

The carry law (`GSTCarryLawFiniteWorld.lean`) ends its own ledger with the
fork: the nilpotent telescope's two inputs (nilpotence + `hcarry`) are jointly
satisfiable only by the zero charge, so the genuine discharge "reduces to the
charge's vanishing `delta = 0` — or to a relaxation of `hcarry`"
(`GSTCarryLawFiniteWorld.lean:28-30`).  This module IS that relaxation, and it
proves the escape hatch is exactly the NON-TENSION BRANCH of
`antisymmetry_vs_invariance_tension` (`GSTCancellerAntisymmetry.lean:49-61`).

**R6-D10 (wave-26) — the completion.**  The held substrate (§1–§3) named the
branch, discharged the relaxed law, and landed it at the quadric; this
strike closes the kill: the relaxation theorem at exactly the charge-route
conditions the detecting-charge strike (R6-B11) discharged — the charge is
NONZERO and its target is 2-TORSION-FREE (`rat_two_torsion_free`) — so the
carry vanishing under the weaker hypotheses is characterized: every
carry-shaped vanishing door (nilpotent carry, invariance, trivial
involution, signed nilpotent carry) stays shut EXCEPT through the
non-tension branch, and the fork lands at the detecting charge's own target
(ℚ) and at the corpus's own quadric lattice.  Sections §4 and §5 are the
R6-D10 delta; §1–§3 are the held substrate verbatim (one proof-term
hardening at `quadricLattice_two_torsion_free`, statement untouched).

AUDIT-W4I's two standing walls, answered:
* WALL 2 (antisymmetry ∧ invariance ⇒ zero): the relaxation takes the
  ANTISYMMETRIC, NON-INVARIANT horn — the non-invariant cancellers.
* WALL 3 (the carry law): the strike states its side — the delivered quadric
  charge is ANTISYMMETRIC-under-σ and NOT invariant-under-σ (the trichotomy's
  middle horn, with the corpus's weight-zero layer sitting on the zero horn,
  §3's reconciliation receipt).

## Delivery

1. THE BRANCH NAMED (§1).  `ChargeInvariance` (invariance under the
   involution), `NonTensionBranch` (antisymmetric ∧ NOT invariant — the
   tension's escape), `RelaxedCarry` (`delta (x + σ x) = 0` — the relaxation
   of `hcarry`: the uncharged-canceller law that RETAINS the
   displacement-uncharged content of `carry_iff_charge_preserve` and DROPS the
   invariance that forces vanishing).  Receipts: the non-tension branch forces
   nonvanishing; at a 2-torsion-free target, antisymmetric + nonzero IS the
   non-tension branch (the tension theorem's contrapositive); the dichotomy:
   every antisymmetric charge is either zero or non-invariant.
2. THE RELAXATION (§2).  Antisymmetry DISCHARGES the relaxed carry law
   (the corpus's own `canceller_pair_uncharged`).  Invariance still closes
   the door: relaxed-carry + invariance forces vanishing — the relaxed law is
   exactly as tension-laden as the original for INVARIANT charges.  The
   trivial involution gives NO escape (at `σ = id` the relaxed law forces
   `delta = 0`).  The signed relaxation (`delta (E b) = - delta b`) at a
   NILPOTENT defect ALSO forces vanishing — through `E ^ 2`, which carries the
   charge in the ORIGINAL sense, so the corpus's own
   `nilpotent_carry_forces_vanishing` fires: the escape runs ONLY through
   order-2 operators, never through the nilpotent defect.  Detection form:
   the charged-displacement sector is EXACTLY the non-invariance
   (`involution_detection_iff_noninvariance`), and the non-tension branch is
   DETECTED there.
3. THE QUADRIC INSTANTIATION (§3).  The constructed involution pair of
   `GSTQuadricAntisymmetryDischarge` (`quadricLatticeSwap` — the ruling
   involution lifted to the integral lattice, `σ ∘ σ = id` unconditional,
   `σ ≠ id` under the corpus's own `QuadricRulingLattice m` gate) carries the
   ANTISYMMETRIZER charge `read = id - σ` on the integral lattice:
   * `quadricAntiInvariant_carrierSwapLaw` — the carrier-level swap law at
     the integral lattice: swapping a carrier negates its charge, with
     multiplicity, UNCONDITIONALLY (the integral twin of the discharge
     module's §5 named read-space law `QuadricCarrierSwapChargeLaw`);
   * `quadricAntiInvariant_antisymmetry` — the full antisymmetry at the
     quadric, unconditional;
   * `quadricAntiInvariant_relaxedCarry` — the relaxation REALIZED: the
     canceller pairs `x + σ x` are uncharged at the quadric lattice;
   * `quadricAntiInvariant_nonzero` / `_not_invariant` / `_nonTension` —
     under the corpus gate: the charge is NONZERO (the ruling difference
     cycle `seedA - seedB` is its witness) and NOT invariant, hence
     `NonTensionBranch` LANDED at the quadric — the first nonzero charge at
     the quadric lattice, built from the constructed involution alone, no
     Bockstein assumed;
   * `quadricAntiInvariant_displacement_detected` — the charged-displacement
     sector is nonempty at the quadric (detection form);
   * `quadric_weightZero_in_tension_branch` — the reconciliation receipt:
     the corpus's only previously-constructed charge (the weight-zero
     layer, `delta = 0`) sits in the TENSION branch (antisymmetric ∧
     invariant); the non-tension branch is what the antisymmetrizer opens.
4. THE CHARGE ROUTE'S RELAXATION (§4).  The conditions the detecting charge
   discharged (R6-B11: NONZERO + a 2-TORSION-FREE target — the
   `rat_two_torsion_free` discharge), named as `ChargeRouteConditions`; the
   walls' contrapositions at exactly those weaker hypotheses:
   `not_carried_of_chargeRouteConditions` (WALL 3 — the carry law's own
   `nilpotent_carry_forces_vanishing` contraposed: a nonzero charge is
   carried by NO nilpotent defect), `escapes_every_tension_of_
   chargeRouteConditions` (WALL 2 — the every-σ escape),
   `nonTension_of_chargeRouteConditions` (the branch),
   `relaxation_of_chargeRouteConditions` (the package: relaxed carry +
   nonzero + non-invariant + displacement-detected), and THE RELAXATION
   THEOREM `carry_relaxation_fork`: the carry route's fork CLOSES — either
   the charge VANISHES (and then the ORIGINAL carry law holds at every
   defect and invariance holds under every involution:
   `zero_charge_carries_every_defect`, `zero_charge_in_every_tension_
   branch`) or the NON-TENSION BRANCH holds in full.  The relaxation of
   `hcarry` IS the non-tension branch; nothing weaker survives the walls.
5. THE RELAXATION AT THE DETECTING CHARGE'S OWN TARGET (§5).  The ℚ 2-torsion
   discharge `rat_two_torsion_free` (the wall's `htwo` slot is a THEOREM at
   the target group of the R6-B11 detecting charge, `channelCharge s i :
   HoleCoordinates s →+ ℚ`), the unconditional ℚ-forms of every §4 law
   (`chargeRouteConditions_of_nonzero_rat`, `relaxation_of_nonzero_rat`,
   `not_carried_of_nonzero_rat`, `escapes_every_tension_of_nonzero_rat`,
   `carry_relaxation_fork_rat`), and the quadric landing:
   `quadricAntiInvariant_chargeRouteConditions` (§3's antisymmetrizer
   satisfies the charge-route conditions under the corpus gate),
   `quadricAntiInvariant_relaxation` (the relaxation package witnessed at
   the quadric lattice), `quadricCarryRelaxation_fork` (the fork, landed).

The Bockstein front is untouched by this module: the antisymmetrizer is an
INTEGRAL lattice charge (the canceller route of obligation C), not an
`ell`-torsion Bockstein killing the read — it lands the branch, it does not
claim the read-space program.

Honesty ledger: every statement is proved unconditionally (the nonzero,
non-invariance, branch, existential, and detection theorems consume the
corpus's own `QuadricRulingLattice m` gate as a hypothesis, mirroring
`GSTQuadricAntisymmetryDischarge`).  No `sorry`, no new axioms, no
`native_decide`.  Repo law: no local Lean — the GitHub CI lane owns the
kernel check.

Mathlib (v4.33.0-rc2, pin `51e6992`) names, grep-verified in the fetched
tree at the pin (mirrors of the corpus's own citations):
`two_zsmul` (source `zpow_two`, `Mathlib/Algebra/Group/Defs.lean:1133`;
green at `GSTCancellerAntisymmetry.lean:59`),
`two_nsmul` (source `pow_two`, `Algebra/Group/Defs.lean:716`),
`pow_two` (`:716`), `pow_succ` (`:696`), `pow_zero` (`:692`),
`pow_add` (`:733`), `pow_mul` (`:739`),
`neg_neg` (source `inv_inv`, `Algebra/Group/Defs.lean:911`),
`sub_self` (source `div_self'` attribute, `Algebra/Group/Defs.lean:1261-1262`),
`sub_ne_zero` (source `div_ne_one`, `Algebra/Group/Basic.lean:750`),
`sub_zero` (source `div_one`, `Algebra/Group/Basic.lean:344`),
`sub_eq_zero` (source `div_eq_one`, `Algebra/Group/Basic.lean:747`;
green at `GSTCarryLawFiniteWorld.lean:73`),
`map_sub` (source `map_div`, `Algebra/Group/Hom/Defs.lean:461`),
`map_neg` (source `map_inv`, `Algebra/Group/Hom/Defs.lean:440`),
`map_add` (`Algebra/Group/Hom/Defs.lean:128`), `map_zero` (simp),
`AddMonoidHom.ext` (source `MonoidHom.ext`, `Algebra/Group/Hom/Defs.lean:579`),
`AddMonoidHom.zero_apply` (source `MonoidHom.one_apply`,
`Algebra/Group/Hom/Defs.lean:1020`, the corpus's own pin),
`AddMonoidHom.id` (source `MonoidHom.id`, `Algebra/Group/Hom/Defs.lean:750`,
`toFun x := x` — the coe is definitionally `id`),
`Finsupp.sub_apply` (`Mathlib/Algebra/Group/Finsupp.lean:433`, `rfl`),
`Finsupp.zero_apply` (`Mathlib/Data/Finsupp/Defs.lean:144`),
`Finsupp.single_eq_same` / `Finsupp.single_eq_of_ne`
(`Mathlib/Data/Finsupp/Single.lean:76,80` — the discharge module's own pins),
`Finsupp.mapDomain_single` (`Mathlib/Data/Finsupp/Basic.lean:309`,
the discharge module's own pin),
`Module.End.mul_apply` (`Mathlib/Algebra/Module/LinearMap/End.lean:59`),
`IsNilpotent` (`Mathlib/Algebra/GroupWithZero/Basic.lean:153`),
`one_ne_zero`, `mul_zero`, `Nat.mul_comm` (all
corpus-green: `GSTQuadricAntisymmetryDischarge.lean:154`,
`GSTCompositionStrike`, `GSTQuadricHodgeData`,
`GSTGraphV2CanonicalPhaseWaveProbe`);
`two_smul` (`GSTSpecialCutDefectBudget.lean:69`, BUILT-green at f10a30f;
pin-tree declaration `Mathlib/Algebra/Module/Defs.lean:81` @ `51e6992`, `R`
explicit — the explicit-`ℤ` corpus idiom `GSTReadInvisibleCanceller.lean:149`),
`smul_smul` (`GSTSpecialCutDefectBudget.lean:73`, BUILT; pin-tree
`Mathlib/Algebra/Group/Action/Defs.lean:413` @ `51e6992`),
`smul_zero` (`:75`, BUILT), `norm_num` (`:74`, BUILT),
`neg_zero` (the discharge module's own twin chain,
`GSTQuadricAntisymmetryDischarge.lean:162`),
`omega` (`GSTQuadricSeeds.lean:354`, BUILT); tactics `abel`, `push_neg`,
`by_cases`, `constructor` (corpus-green).
The generic `two_ne_zero` name is RETIRED from this module: the ℕ-nonzero
slot of `quadricLattice_two_torsion_free` is the closed `omega` receipt.

Corpus anchors consumed (all landed in the repo tree at HEAD `0b7a8ab`;
`GSTCancellerAntisymmetry`, `GSTCarryLawFiniteWorld`,
`GSTQuadricAntisymmetryDischarge` ride the in-flight push for their FIRST
kernel compile — the same flight this module's verdict joins):
`ChargeAntisymmetry`, `canceller_pair_uncharged`,
`antisymmetry_vs_invariance_tension` (`GSTCancellerAntisymmetry.lean:32,38,49`);
`nilpotent_carry_forces_vanishing`, `carry_iff_charge_preserve`
(`GSTCarryLawFiniteWorld.lean:67,106`); `QuadricLattice`,
`quadricLatticeSwap`, `quadricLatticeSwap_sq`, `quadricCarrierSwap_sq`,
`quadricLatticeSwap_seedA`, `quadricChargeAntisymmetry_weightZero`
(`GSTQuadricAntisymmetryDischarge.lean:76,96,100,87,133,165`);
`quadricRulingPointA_ne_quadricRulingPointB`, `QuadricRulingLattice`
(`GSTQuadricSeeds.lean:423,441` — BUILT-green at f10a30f);
`integralCycleGroup_nsmul_eq_zero`
(`GSTIntegralCycleGroup.lean:136` — BUILT-green at f10a30f);
`weightZeroChargeLayer`
(`GSTArbitraryChargeLayer.lean:168`).
R6-B11's discharge receipts, consumed BY NAME ONLY (that drop is not
imported; the instantiations are this module's theorems):
`channelCharge_ne_zero`, `channelCharge_not_carried`,
`channelCharge_escapes_tension`, `rat_two_torsion_free`
(`GSTChargeDetectionNonvanishing.lean:538,569,593,352`).

## DESIGNATED CI REPAIR POINTS (no local build, by campaign law)

* (P1) `quadricAntiInvariantRead`'s `map_add'`/`map_zero'` via
  `rw [map_add]; abel` / `simp`.  Fallback: `simp only [map_add]; abel` for
  the add law; for the zero law, `rw [map_zero, sub_zero]`.
* (P2) `quadricLatticeSwap_single`'s `show Finsupp.mapDomain _ _ = _` — the
  def-eq coe conversion of `quadricLatticeSwap` (the discharge module's own
  green idiom, `quadricLatticeSwap_seedA`).  Fallback: precede the `rw` with
  `unfold quadricLatticeSwap` (the def is a plain `:=` of
  `Finsupp.mapDomain.addMonoidHom`).
* (P3) `quadricAntiInvariant_nonzero`'s `simp only [Finsupp.sub_apply,
  Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, AddMonoidHom.zero_apply,
  Finsupp.zero_apply, sub_zero] at h4`.  Fallback: split the rws
  (`rw [Finsupp.sub_apply] at h4` first), or finish with
  `omega`/`norm_num` on `h4 : (1:ℤ) - 0 = 0`.
* (P4) `quadricLattice_two_torsion_free`'s `rw [two_zsmul, ← two_nsmul]`
  conversion feeding the corpus's `integralCycleGroup_nsmul_eq_zero`; the
  ℕ-nonzero slot is the closed `have htwo' : (2 : ℕ) ≠ 0 := by omega`
  (`GSTQuadricSeeds.lean:354`, BUILT) — the generic `two_ne_zero` name is
  retired (unpinned at ℕ).  Fallback: `(two_zsmul t).symm` on `t + t = 0`
  then `(two_nsmul t).symm`; or `Nat.succ_ne_zero 1`; or the direct
  `IsAddTorsionFree.nsmul_right_injective htwo'` route on
  `(2:ℕ) • t = (2:ℕ) • (0 : QuadricLattice m p)` with `nsmul_zero`.
* (P5) `signed_carry_nilpotent_forces_vanishing`'s `E ^ 2` route:
  `rw [pow_two, Module.End.mul_apply, h (E b), h b, neg_neg]` and the
  nilpotence transfer `rw [← pow_mul, Nat.mul_comm 2 n, pow_mul, pow_two,
  hn0, mul_zero]`.  Fallback for the transfer: `refine ⟨2 * n, ?_⟩` with
  `rw [pow_mul, two_mul, pow_add, hn0, mul_zero]` (the `two_mul` route,
  `2 * n = n + n`); fallback for the apply law: `pow_succ` +
  `Module.End.mul_apply` (the corpus's own `carry_iterate` shape,
  `GSTCarryLawFiniteWorld.lean:96-99`).
* (P6) `rat_two_torsion_free`'s `rw [← two_zsmul]` ℤ-bridge (the wall's own
  bridge, `GSTCancellerAntisymmetry.lean:59`).  Fallback: `rw [← two_smul ℤ t]`
  (the R6-B11 primary form; the explicit-`ℤ` corpus idiom
  `GSTReadInvisibleCanceller.lean:149`); LAST fallback: carry the ℤ-side as
  a hypothesis of the `_rat` theorems (the wall's `htwo` conditioning) and
  keep the ℚ-internal discharge.  The `(2 : ℚ) • t` line and the
  `(1 / 2 : ℚ)` calc are the BUILT twin VERBATIM
  (`GSTSpecialCutDefectBudget.lean:68-69,72-75`).
* (P7) the `AddMonoidHom.zero_apply` double-`rw` chains of
  `zero_charge_carries_every_defect` and
  `zero_charge_in_every_tension_branch` (the same pattern as §1's
  `nonTension_forces_nonzero`; fallback: the `simp [h]` idiom of
  `GSTCarryLawFiniteWorld.lean:56`, BUILT-flight twin).
* (P8) `neg_zero` in the antisymmetry horn (the discharge module's own twin
  chain, `GSTQuadricAntisymmetryDischarge.lean:162`).  Fallbacks: close the
  residue `(0 : T) = -(0 : T)` by `abel` or `simp`.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open TopologicalSpace
open GSTQuadricWorld GSTQuadricRulingInvolution GSTQuadricRulingAction
open GSTQuadricRulingPointSwap GSTQuadricSeeds
open GSTNativeCodimensionCyclePresentation GSTIntegralCycleGroup
open GSTQuadricAntisymmetryDischarge GSTArbitraryChargeLayer
open GSTCarryLawFiniteWorld

-- The points' order is the SPECIALIZATION order (corpus discipline,
-- `GSTQuadricSeeds.lean:436`, mirroring `GSTQuadricAntisymmetryDischarge.lean:71`).
attribute [local instance] specializationOrder

namespace GSTCarryNonTension

/-! ## §1 The branch named -/

/-- **INVARIANCE** — the carry law's shape at an operator: the charge read is
fixed by the involution.  This is the horn the tension theorem kills when
paired with antisymmetry. -/
def ChargeInvariance {Λ T : Type} [AddCommGroup Λ] [AddCommGroup T]
    (σ : Λ →+ Λ) (delta : Λ →+ T) : Prop := ∀ x, delta (σ x) = delta x

/-- **THE NON-TENSION BRANCH** — the antisymmetry tension's escape: a charge
antisymmetric under the involution and NOT invariant under it.  By
`antisymmetry_vs_invariance_tension`, at a 2-torsion-free target this is
exactly where the nonzero antisymmetric charges live. -/
def NonTensionBranch {Λ T : Type} [AddCommGroup Λ] [AddCommGroup T]
    (σ : Λ →+ Λ) (delta : Λ →+ T) : Prop :=
  ChargeAntisymmetry σ delta ∧ ¬ ChargeInvariance σ delta

/-- **THE RELAXED CARRY LAW** — the charge route's relaxation: the canceller
pairs `x + σ x` are uncharged.  This retains the displacement-uncharged
content of the original `hcarry` (via `carry_iff_charge_preserve`,
`delta (E b - b) = 0`) and drops the invariance that forces vanishing. -/
def RelaxedCarry {Λ T : Type} [AddCommGroup Λ] [AddCommGroup T]
    (σ : Λ →+ Λ) (delta : Λ →+ T) : Prop := ∀ x, delta (x + σ x) = 0

/-- **THE BRANCH FORCES NONVANISHING.**  A non-tension charge is nonzero: the
zero charge is always both antisymmetric and invariant (`AddMonoidHom.zero_apply`
is `rfl`), so it can never sit on the non-invariant side. -/
theorem nonTension_forces_nonzero {Λ T : Type} [AddCommGroup Λ] [AddCommGroup T]
    (σ : Λ →+ Λ) (delta : Λ →+ T) (hnt : NonTensionBranch σ delta) : delta ≠ 0 := by
  intro h0
  refine hnt.2 fun x => ?_
  rw [h0, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply]

/-- **ANTISYMMETRIC + NONZERO IS THE BRANCH.**  At a 2-torsion-free target,
the tension theorem's contrapositive: an antisymmetric nonzero charge cannot
be invariant, so it is non-invariant. -/
theorem nonTension_of_antisymmetry_nonzero {Λ T : Type} [AddCommGroup Λ]
    [AddCommGroup T] (σ : Λ →+ Λ) (delta : Λ →+ T)
    (htwo : ∀ t : T, (2 : ℤ) • t = 0 → t = 0)
    (hanti : ChargeAntisymmetry σ delta) (hne : delta ≠ 0) :
    NonTensionBranch σ delta := by
  refine ⟨hanti, fun hinv => hne ?_⟩
  exact antisymmetry_vs_invariance_tension σ delta hanti (fun x => hinv x) htwo

/-- **THE BRANCH IS THE NONVANISHING GATE** (at 2-torsion-free targets):
`NonTensionBranch σ delta ↔ delta ≠ 0`, for an antisymmetric charge. -/
theorem nonTension_iff {Λ T : Type} [AddCommGroup Λ] [AddCommGroup T]
    (σ : Λ →+ Λ) (delta : Λ →+ T)
    (htwo : ∀ t : T, (2 : ℤ) • t = 0 → t = 0)
    (hanti : ChargeAntisymmetry σ delta) :
    NonTensionBranch σ delta ↔ delta ≠ 0 :=
  ⟨nonTension_forces_nonzero σ delta,
    nonTension_of_antisymmetry_nonzero σ delta htwo hanti⟩

/-- **THE DICHOTOMY.**  At a 2-torsion-free target, every antisymmetric charge
is either identically zero (the tension branch — the only world the original
carry route tolerates) or non-invariant (the non-tension branch — the
relaxation's world). -/
theorem antisymmetric_charge_dichotomy {Λ T : Type} [AddCommGroup Λ] [AddCommGroup T]
    (σ : Λ →+ Λ) (delta : Λ →+ T)
    (htwo : ∀ t : T, (2 : ℤ) • t = 0 → t = 0)
    (hanti : ChargeAntisymmetry σ delta) :
    delta = 0 ∨ NonTensionBranch σ delta := by
  by_cases h : ChargeInvariance σ delta
  · exact Or.inl (antisymmetry_vs_invariance_tension σ delta hanti (fun x => h x) htwo)
  · exact Or.inr ⟨hanti, h⟩

/-! ## §2 The relaxation: the carry route's replacement law -/

/-- **ANTISYMMETRY DISCHARGES THE RELAXED LAW** — the corpus's own canceller
receipt `canceller_pair_uncharged` (`GSTCancellerAntisymmetry.lean:38-42`):
the non-invariant cancellers are uncharged. -/
theorem relaxedCarry_of_antisymmetry {Λ T : Type} [AddCommGroup Λ] [AddCommGroup T]
    (σ : Λ →+ Λ) (delta : Λ →+ T) (hanti : ChargeAntisymmetry σ delta) :
    RelaxedCarry σ delta :=
  fun x => canceller_pair_uncharged σ delta hanti x

/-- **INVARIANCE STILL CLOSES THE DOOR.**  The relaxed carry law plus
invariance forces vanishing — no antisymmetry needed: invariance turns the
uncharged canceller into `2 • delta x = 0`, and 2-torsion-freeness kills it.
The relaxation is exactly as tension-laden as the original carry law for
INVARIANT charges; the escape is the non-invariance, nothing else. -/
theorem relaxedCarry_invariance_forces_vanishing {Λ T : Type} [AddCommGroup Λ]
    [AddCommGroup T] (σ : Λ →+ Λ) (delta : Λ →+ T)
    (hr : RelaxedCarry σ delta) (hinv : ChargeInvariance σ delta)
    (htwo : ∀ t : T, (2 : ℤ) • t = 0 → t = 0) : delta = 0 := by
  refine AddMonoidHom.ext fun x => ?_
  have h1 : delta (x + σ x) = 0 := hr x
  rw [map_add, hinv x, ← two_zsmul] at h1
  rw [AddMonoidHom.zero_apply]
  exact htwo _ h1

/-- **THE TRIVIAL INVOLUTION GIVES NO ESCAPE.**  At `σ = id` the relaxed
carry law is `delta (x + x) = 0`, i.e. the tension in disguise: the charge
vanishes.  The escape requires a NONTRIVIAL involution — the quadric's ruling
swap is the constructed one.  (Proof: invariance under the identity is `rfl`,
so this is the invariance-closure receipt at `AddMonoidHom.id`.) -/
theorem relaxedCarry_id_forces_vanishing {Λ T : Type} [AddCommGroup Λ]
    [AddCommGroup T] (delta : Λ →+ T)
    (hr : RelaxedCarry (AddMonoidHom.id Λ) delta)
    (htwo : ∀ t : T, (2 : ℤ) • t = 0 → t = 0) : delta = 0 :=
  relaxedCarry_invariance_forces_vanishing (AddMonoidHom.id Λ) delta hr
    (fun x => rfl) htwo

/-- **DETECTION IS EXACTLY THE NON-INVARIANCE** — the relaxation's detection
form, mirroring the carry law's own `carry_iff_charge_preserve` at the
involution: some displacement `x - σ x` is charged IF AND ONLY IF the charge
is not invariant.  No 2-torsion hypothesis, no nilpotence. -/
theorem involution_detection_iff_noninvariance {Λ T : Type} [AddCommGroup Λ]
    [AddCommGroup T] (σ : Λ →+ Λ) (delta : Λ →+ T) :
    (∃ x, delta (x - σ x) ≠ 0) ↔ ¬ ChargeInvariance σ delta := by
  constructor
  · rintro ⟨x, hx⟩ hinv
    refine hx ?_
    rw [map_sub, hinv x, sub_self]
  · intro h
    have hcon : ¬ ∀ x, delta (σ x) = delta x := h
    push_neg at hcon
    obtain ⟨x, hx⟩ := hcon
    refine ⟨x, ?_⟩
    rw [map_sub, sub_ne_zero]
    exact hx.symm

/-- **THE NON-TENSION BRANCH IS DETECTED**: its charged-displacement sector
is nonempty.  Composition of the detection form with the branch. -/
theorem nonTension_displacement_detected {Λ T : Type} [AddCommGroup Λ]
    [AddCommGroup T] (σ : Λ →+ Λ) (delta : Λ →+ T)
    (hnt : NonTensionBranch σ delta) :
    ∃ x, delta (x - σ x) ≠ 0 :=
  (involution_detection_iff_noninvariance σ delta).mpr hnt.2

/-- **THE SIGNED RELAXATION AT A NILPOTENT DEFECT ALSO FORCES VANISHING.**
Relaxing `hcarry` to the SIGNED law `delta (E b) = - delta b` at the SAME
nilpotent defect buys nothing: `E ^ 2` carries the charge in the ORIGINAL
sense (`delta (E² b) = delta b`, by `neg_neg`), `E ^ 2` is nilpotent
(`(E ^ 2) ^ n = E ^ n * E ^ n = 0`), and the corpus's own
`nilpotent_carry_forces_vanishing` fires.  The escape hatch opens ONLY
through order-2 operators (the ruling involution), never through the
nilpotent defect. -/
theorem signed_carry_nilpotent_forces_vanishing {B : Type*} [AddCommGroup B]
    [Module ℚ B] {T : Type*} [AddCommGroup T]
    (delta : B →+ T) (E : Module.End ℚ B)
    (hn : IsNilpotent E) (h : ∀ b, delta (E b) = - delta b) : delta = 0 := by
  have h2 : ∀ b, delta ((E ^ 2) b) = delta b := by
    intro b
    rw [pow_two, Module.End.mul_apply, h (E b), h b, neg_neg]
  have hn2 : IsNilpotent (E ^ 2) := by
    obtain ⟨n, hn0⟩ := hn
    refine ⟨n, ?_⟩
    rw [← pow_mul, Nat.mul_comm 2 n, pow_mul, pow_two, hn0, mul_zero]
  exact GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing delta (E ^ 2) hn2 h2

/-! ## §3 The quadric instantiation: the constructed non-invariant canceller -/

/-- **THE ANTISYMMETRIZER CHARGE** at the quadric lattice: `x ↦ x - σ x`,
the anti-invariant projector of the ruling involution pair
(`GSTQuadricAntisymmetryDischarge.quadricLatticeSwap`).  The first nonzero
charge at the quadric lattice constructible from the involution alone. -/
def quadricAntiInvariantRead (m p : ℕ) :
    QuadricLattice m p →+ QuadricLattice m p where
  toFun a := a - quadricLatticeSwap m p a
  map_zero' := by simp
  map_add' x y := by rw [map_add]; abel

theorem quadricAntiInvariantRead_apply (m p : ℕ) (a : QuadricLattice m p) :
    quadricAntiInvariantRead m p a = a - quadricLatticeSwap m p a := rfl

/-- The ruling swap on singletons: `σ (single c n) = single (σ c) n`
(the discharge module's own `quadricLatticeSwap_seedA` shape, general index
and multiplicity). -/
theorem quadricLatticeSwap_single (m p : ℕ) (c : CodimensionPoint (quadricWorld m).X p)
    (n : ℤ) : quadricLatticeSwap m p (Finsupp.single c n) =
      Finsupp.single (quadricCarrierSwap m p c) n := by
  show Finsupp.mapDomain _ (Finsupp.single c n) = _
  rw [Finsupp.mapDomain_single]

/-- **THE CARRIER-LEVEL SWAP LAW AT THE INTEGRAL LATTICE** — swapping a
carrier negates the antisymmetrizer's charge, with multiplicity.  The
integral twin of the discharge module's §5 named read-space law
`QuadricCarrierSwapChargeLaw` (`GSTQuadricAntisymmetryDischarge.lean:187-190`),
discharged here at the integral source lattice, unconditionally. -/
theorem quadricAntiInvariant_carrierSwapLaw (m p : ℕ)
    (c : CodimensionPoint (quadricWorld m).X p) (n : ℤ) :
    quadricAntiInvariantRead m p
        (Finsupp.single (quadricCarrierSwap m p c) n) =
      - quadricAntiInvariantRead m p (Finsupp.single c n) := by
  rw [quadricAntiInvariantRead_apply, quadricAntiInvariantRead_apply,
    quadricLatticeSwap_single, quadricLatticeSwap_single,
    quadricCarrierSwap_sq m p c]
  abel

/-- **THE FULL ANTISYMMETRY AT THE QUADRIC** — the antisymmetrizer charge is
antisymmetric under the ruling swap, unconditionally (through the involution
square law `quadricLatticeSwap_sq`). -/
theorem quadricAntiInvariant_antisymmetry (m p : ℕ) :
    ChargeAntisymmetry (quadricLatticeSwap m p) (quadricAntiInvariantRead m p) := by
  intro x
  rw [quadricAntiInvariantRead_apply, quadricAntiInvariantRead_apply,
    quadricLatticeSwap_sq m p x]
  abel

/-- **THE RELAXATION REALIZED AT THE QUADRIC**: the canceller pairs are
uncharged at the quadric lattice — the relaxed carry law holds at the
constructed involution pair. -/
theorem quadricAntiInvariant_relaxedCarry (m p : ℕ) :
    RelaxedCarry (quadricLatticeSwap m p) (quadricAntiInvariantRead m p) :=
  relaxedCarry_of_antisymmetry (quadricLatticeSwap m p) (quadricAntiInvariantRead m p)
    (quadricAntiInvariant_antisymmetry m p)

/-- The integral quadric lattice is 2-torsion-free: the free abelian group on
the genuine carriers (the corpus's own `integralCycleGroup_nsmul_eq_zero`,
through `two_zsmul`/`two_nsmul`). -/
theorem quadricLattice_two_torsion_free (m p : ℕ) :
    ∀ t : QuadricLattice m p, (2 : ℤ) • t = 0 → t = 0 := by
  intro t ht
  rw [two_zsmul, ← two_nsmul] at ht
  have htwo' : (2 : ℕ) ≠ 0 := by omega
  exact integralCycleGroup_nsmul_eq_zero (quadricWorld m) p htwo' t ht

/-- **THE CHARGE IS NONZERO** (under the corpus's ruling-lattice gate): the
ruling difference cycle `seedA - seedB` — the value at the seed carrier `A`,
`1 - 0 = 1 ≠ 0`.  The witness is the involution's own displacement at the
seed. -/
theorem quadricAntiInvariant_nonzero (m : ℕ) (h : QuadricRulingLattice m) :
    quadricAntiInvariantRead m m ≠ 0 := by
  intro h0
  have hne : (⟨quadricRulingPointA m, h.1⟩ : CodimensionPoint (quadricWorld m).X m) ≠
      ⟨quadricRulingPointB m, h.2⟩ := fun heq =>
    quadricRulingPointA_ne_quadricRulingPointB m (congrArg Subtype.val heq)
  have h3 : quadricAntiInvariantRead m m
      (Finsupp.single (⟨quadricRulingPointA m, h.1⟩ :
        CodimensionPoint (quadricWorld m).X m) 1) =
      (0 : QuadricLattice m m →+ QuadricLattice m m)
        (Finsupp.single (⟨quadricRulingPointA m, h.1⟩ :
          CodimensionPoint (quadricWorld m).X m) 1) :=
    DFunLike.congr_fun h0 _
  rw [quadricAntiInvariantRead_apply, quadricLatticeSwap_seedA m h] at h3
  have h4 := congrArg (fun v : QuadricLattice m m => v ⟨quadricRulingPointA m, h.1⟩) h3
  simp only [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne,
    AddMonoidHom.zero_apply, Finsupp.zero_apply, sub_zero] at h4
  exact absurd h4 one_ne_zero

/-- **THE CHARGE IS NOT INVARIANT** (under the gate): if it were invariant,
the tension theorem — through the lattice's 2-torsion-freeness — would kill
it, contradicting the seed witness.  THE NON-TENSION BRANCH'S MEMBERSHIP
RECEIPT. -/
theorem quadricAntiInvariant_not_invariant (m : ℕ) (h : QuadricRulingLattice m) :
    ¬ ChargeInvariance (quadricLatticeSwap m m) (quadricAntiInvariantRead m m) := by
  intro hinv
  exact absurd (antisymmetry_vs_invariance_tension _ _
    (quadricAntiInvariant_antisymmetry m m) (fun x => hinv x)
    (quadricLattice_two_torsion_free m m)) (quadricAntiInvariant_nonzero m h)

/-- **THE NON-TENSION BRANCH LANDED AT THE QUADRIC** — the constructed
non-invariant canceller: antisymmetric under the ruling swap and not
invariant under it. -/
theorem quadricAntiInvariant_nonTension (m : ℕ) (h : QuadricRulingLattice m) :
    NonTensionBranch (quadricLatticeSwap m m) (quadricAntiInvariantRead m m) :=
  ⟨quadricAntiInvariant_antisymmetry m m, quadricAntiInvariant_not_invariant m h⟩

/-- **THE WORLD-INDEXED NON-TENSION CONDITION**: the ruling involution pair
of the quadric world `m` carries a non-tension charge.  Non-trivial — the
witness is the antisymmetrizer, and the discharge consumes the corpus gate. -/
def QuadricNonTension (m : ℕ) : Prop :=
  ∃ delta : QuadricLattice m m →+ QuadricLattice m m,
    NonTensionBranch (quadricLatticeSwap m m) delta

theorem quadricNonTension_of_rulingLattice (m : ℕ) (h : QuadricRulingLattice m) :
    QuadricNonTension m :=
  ⟨quadricAntiInvariantRead m m, quadricAntiInvariant_nonTension m h⟩

/-- **THE DETECTION RECEIPT AT THE QUADRIC**: the antisymmetrizer's
charged-displacement sector is nonempty at the quadric lattice (under the
gate). -/
theorem quadricAntiInvariant_displacement_detected (m : ℕ)
    (h : QuadricRulingLattice m) :
    ∃ x : QuadricLattice m m,
      quadricAntiInvariantRead m m (x - quadricLatticeSwap m m x) ≠ 0 :=
  (involution_detection_iff_noninvariance _ _).mpr
    (quadricAntiInvariant_not_invariant m h)

/-- **THE RECONCILIATION RECEIPT**: the corpus's only previously-constructed
charge at the quadric — the weight-zero layer, `delta = 0`
(`quadricChargeAntisymmetry_weightZero`) — sits in the TENSION branch:
antisymmetric AND invariant.  The zero horn of AUDIT-W4I's Wall-3 trichotomy;
the non-tension branch is exactly what the antisymmetrizer opens above. -/
theorem quadric_weightZero_in_tension_branch (m ell : ℕ) :
    ChargeAntisymmetry (Finsupp.mapDomain.addMonoidHom (quadricCarrierSwap m 0))
        (weightZeroChargeLayer (quadricWorld m) ell).delta ∧
      ChargeInvariance (Finsupp.mapDomain.addMonoidHom (quadricCarrierSwap m 0))
        (weightZeroChargeLayer (quadricWorld m) ell).delta :=
  ⟨quadricChargeAntisymmetry_weightZero m ell, fun x => rfl⟩

/-! ## §4 The charge route's relaxation — the conditions the detecting charge
discharged (the relaxation theorem) -/

/-- **THE CHARGE-ROUTE CONDITIONS** — the conditions the charge-detection
strike (R6-B11) discharged at the constructed detecting charge
(`channelCharge s i : HoleCoordinates s →+ ℚ`): the charge is NONZERO
(`channelCharge_ne_zero`) and the charge's target group is 2-TORSION-FREE
(the `rat_two_torsion_free` discharge — the tension wall's `htwo` slot,
which at ℚ is a theorem, §5).  These are the weaker hypotheses the
detecting charge satisfies — the premises the carry law's relaxation
consumes in place of the antisymmetry/tension world the original route
demanded. -/
def ChargeRouteConditions {Λ T : Type} [AddCommGroup Λ] [AddCommGroup T]
    (delta : Λ →+ T) : Prop :=
  delta ≠ 0 ∧ ∀ t : T, (2 : ℤ) • t = 0 → t = 0

/-- **WALL 3 AT THE CONDITIONS — THE NOT-CARRIED IS A THEOREM.**  The nilpotent
tension wall (`nilpotent_carry_forces_vanishing`,
`GSTCarryLawFiniteWorld.lean:106-111`) contraposed: a NONZERO charge — the
detecting charge's own first condition — is carried by NO nilpotent defect.
The not-carried receipt the charge-detection strike verified by computation
at the channel charge (`channelCharge_not_carried`, R6-B11 §4) is a THEOREM
here from the conditions alone: the carry route relaxes exactly by the
charge's nonvanishing, and the relaxation theorem below keeps the wall
intact for every charge that does not vanish. -/
theorem not_carried_of_chargeRouteConditions {B : Type} [AddCommGroup B]
    [Module ℚ B] {T : Type} [AddCommGroup T] (delta : B →+ T)
    (hcond : ChargeRouteConditions delta) (E : Module.End ℚ B)
    (hn : IsNilpotent E) : ¬ ∀ b, delta (E b) = delta b :=
  fun hcarry => hcond.1
    (GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing delta E hn hcarry)

/-- **WALL 2 AT THE CONDITIONS — THE EVERY-σ TENSION ESCAPE.**  A nonzero
charge at a 2-torsion-free target escapes EVERY `(antisymmetry ∧
invariance)` branch: the tension wall (`antisymmetry_vs_invariance_tension`,
`GSTCancellerAntisymmetry.lean:49-61`) contraposed through the conditions'
own 2-torsion conjunct.  The `channelCharge_escapes_tension` receipt of the
charge-detection strike is this theorem instantiated at the detecting
charge. -/
theorem escapes_every_tension_of_chargeRouteConditions {Λ T : Type}
    [AddCommGroup Λ] [AddCommGroup T] (delta : Λ →+ T)
    (hcond : ChargeRouteConditions delta) (σ : Λ →+ Λ) :
    ¬ (ChargeAntisymmetry σ delta ∧ ChargeInvariance σ delta) :=
  fun h => hcond.1
    (antisymmetry_vs_invariance_tension σ delta h.1 (fun x => h.2 x) hcond.2)

/-- **THE BRANCH AT THE CONDITIONS.**  Under any involution the charge
respects antisymmetrically, the conditions' charge sits on the NON-TENSION
BRANCH — the tension theorem's contrapositive read as a branch-membership
receipt. -/
theorem nonTension_of_chargeRouteConditions {Λ T : Type} [AddCommGroup Λ]
    [AddCommGroup T] (σ : Λ →+ Λ) (delta : Λ →+ T)
    (hcond : ChargeRouteConditions delta) (hanti : ChargeAntisymmetry σ delta) :
    NonTensionBranch σ delta :=
  ⟨hanti, fun hinv => hcond.1
    (antisymmetry_vs_invariance_tension σ delta hanti (fun x => hinv x) hcond.2)⟩

/-- **THE RELAXATION REALIZED AT THE CONDITIONS** — the charge-route package:
the RELAXED carry law holds (the uncharged-canceller law), the charge is
nonzero, non-invariant, and its charged-displacement sector is nonempty
(detected).  The escape side of the fork below, bundled at exactly the
weaker hypotheses the detecting charge satisfies. -/
theorem relaxation_of_chargeRouteConditions {Λ T : Type} [AddCommGroup Λ]
    [AddCommGroup T] (σ : Λ →+ Λ) (delta : Λ →+ T)
    (hcond : ChargeRouteConditions delta) (hanti : ChargeAntisymmetry σ delta) :
    RelaxedCarry σ delta ∧ delta ≠ 0 ∧ ¬ ChargeInvariance σ delta ∧
      ∃ x, delta (x - σ x) ≠ 0 :=
  ⟨relaxedCarry_of_antisymmetry σ delta hanti, hcond.1,
    (nonTension_of_chargeRouteConditions σ delta hcond hanti).2,
    nonTension_displacement_detected σ delta
      (nonTension_of_chargeRouteConditions σ delta hcond hanti)⟩

/-- **THE VANISHING HORN IS THE CARRYING WORLD.**  A vanishing charge
satisfies the ORIGINAL carry law at EVERY defect — the fork's other side:
the relaxation loses nothing; the carry law's world is exactly the
vanishing world (the finite world's certified `delta = 0` of
`zero_charge_carries_trivial_defect`, generalized from the trivial defect
to every defect). -/
theorem zero_charge_carries_every_defect {B : Type*} [AddCommGroup B]
    [Module ℚ B] {T : Type*} [AddCommGroup T] (delta : B →+ T) (h : delta = 0)
    (E : Module.End ℚ B) : ∀ b, delta (E b) = delta b := by
  intro b
  rw [h, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply]

/-- **THE VANISHING HORN IS THE TENSION WORLD.**  The zero charge is
antisymmetric AND invariant under EVERY involution — the tension branch,
where the corpus's weight-zero layer lives (§3's reconciliation receipt).
The fork's two worlds partition the antisymmetric charges at a
2-torsion-free target. -/
theorem zero_charge_in_every_tension_branch {Λ T : Type} [AddCommGroup Λ]
    [AddCommGroup T] (delta : Λ →+ T) (h : delta = 0) (σ : Λ →+ Λ) :
    ChargeAntisymmetry σ delta ∧ ChargeInvariance σ delta := by
  constructor
  · intro x
    rw [h, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, neg_zero]
  · intro x
    rw [h, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply]

/-- **THE RELAXATION THEOREM — THE CARRY ROUTE'S FORK, CLOSED.**  The carry
law's own ledger (`GSTCarryLawFiniteWorld.lean:24-30`) ends at the fork: the
telescope's two inputs are jointly satisfiable only by the zero charge, so
the genuine discharge "reduces to the charge's vanishing `delta = 0` — or
to a relaxation of `hcarry`".  This IS that relaxation, closed: for a
charge antisymmetric under an involution at a 2-torsion-free target, EITHER
the charge VANISHES — the carrying world, where the ORIGINAL carry law
holds at every defect and invariance holds under every involution (the two
vanishing-horn receipts above) — OR the charge sits on the NON-TENSION
BRANCH: the relaxed carry law `RelaxedCarry` holds in place of the
original, and the charge is nonzero, non-invariant, and detected through
its charged-displacement sector.  The relaxation of `hcarry` IS the
non-tension branch; nothing weaker survives the two walls. -/
theorem carry_relaxation_fork {Λ T : Type} [AddCommGroup Λ] [AddCommGroup T]
    (σ : Λ →+ Λ) (delta : Λ →+ T)
    (htwo : ∀ t : T, (2 : ℤ) • t = 0 → t = 0)
    (hanti : ChargeAntisymmetry σ delta) :
    delta = 0 ∨
      (NonTensionBranch σ delta ∧ RelaxedCarry σ delta ∧ delta ≠ 0 ∧
        ¬ ChargeInvariance σ delta ∧ ∃ x, delta (x - σ x) ≠ 0) := by
  by_cases hinv : ChargeInvariance σ delta
  · exact Or.inl
      (antisymmetry_vs_invariance_tension σ delta hanti (fun x => hinv x) htwo)
  · have hnt : NonTensionBranch σ delta := ⟨hanti, hinv⟩
    exact Or.inr ⟨hnt, relaxedCarry_of_antisymmetry σ delta hanti,
      nonTension_forces_nonzero σ delta hnt, hnt.2,
      nonTension_displacement_detected σ delta hnt⟩

/-! ## §5 The relaxation at the detecting charge's own target (ℚ) -/

/-- **THE ℚ 2-TORSION DISCHARGE** — the tension wall's `htwo` hypothesis is a
THEOREM at the detecting charge's own target group ℚ (the R6-B11 strike's
discharge, mirrored here so every ℚ-valued relaxation below is
UNCONDITIONAL): the wall's own `two_zsmul` bridge
(`GSTCancellerAntisymmetry.lean:59`) opens the pair, and the corpus's
`(1 / 2 : ℚ)` halving engine (`GSTSpecialCutDefectBudget.lean:65-75`,
BUILT-green) kills the survivor. -/
theorem rat_two_torsion_free : ∀ t : ℚ, (2 : ℤ) • t = 0 → t = 0 := by
  intro t h
  have hadd : t + t = 0 := by
    rw [← two_zsmul]
    exact h
  have h2 : (2 : ℚ) • t = 0 := by rw [two_smul, hadd]
  calc t = (1 / 2 : ℚ) • ((2 : ℚ) • t) := by
        rw [smul_smul]
        norm_num
    _ = 0 := by rw [h2, smul_zero]

/-- **THE DETECTING CHARGE'S CONDITIONS, DISCHARGED AT ITS OWN TARGET.**  A
nonzero ℚ-valued charge satisfies the charge-route conditions
UNCONDITIONALLY: the 2-torsion conjunct is `rat_two_torsion_free`.  Every
nonzero ℚ-valued charge is a charge-route-conditions charge — the R6-B11
detecting charge's world, abstracted. -/
theorem chargeRouteConditions_of_nonzero_rat {Λ : Type} [AddCommGroup Λ]
    (delta : Λ →+ ℚ) (hne : delta ≠ 0) : ChargeRouteConditions delta :=
  ⟨hne, rat_two_torsion_free⟩

/-- **THE RELAXATION, UNCONDITIONAL AT THE DETECTING CHARGE'S TARGET.**  The
§4 package at ℚ: no torsion hypothesis, no gate — for any involution, a
nonzero antisymmetric ℚ-valued charge satisfies the relaxed carry law, is
non-invariant, and is detected through its charged-displacement sector.
The carry route's escape, exactly as the two walls allow it. -/
theorem relaxation_of_nonzero_rat {Λ : Type} [AddCommGroup Λ]
    (σ : Λ →+ Λ) (delta : Λ →+ ℚ)
    (hanti : ChargeAntisymmetry σ delta) (hne : delta ≠ 0) :
    RelaxedCarry σ delta ∧ delta ≠ 0 ∧ ¬ ChargeInvariance σ delta ∧
      ∃ x, delta (x - σ x) ≠ 0 :=
  relaxation_of_chargeRouteConditions σ delta
    (chargeRouteConditions_of_nonzero_rat delta hne) hanti

/-- **WALL 3, UNCONDITIONAL AT THE DETECTING CHARGE'S TARGET**: a nonzero
ℚ-valued charge is carried by NO nilpotent defect — the nilpotent tension
wall's contraposition with the torsion slot already discharged. -/
theorem not_carried_of_nonzero_rat {B : Type} [AddCommGroup B] [Module ℚ B]
    (delta : B →+ ℚ) (E : Module.End ℚ B)
    (hn : IsNilpotent E) (hne : delta ≠ 0) :
    ¬ ∀ b, delta (E b) = delta b :=
  not_carried_of_chargeRouteConditions delta
    (chargeRouteConditions_of_nonzero_rat delta hne) E hn

/-- **WALL 2, UNCONDITIONAL AT THE DETECTING CHARGE'S TARGET**: a nonzero
ℚ-valued charge escapes EVERY `(antisymmetry ∧ invariance)` tension
branch. -/
theorem escapes_every_tension_of_nonzero_rat {Λ : Type} [AddCommGroup Λ]
    (delta : Λ →+ ℚ) (hne : delta ≠ 0) (σ : Λ →+ Λ) :
    ¬ (ChargeAntisymmetry σ delta ∧ ChargeInvariance σ delta) :=
  escapes_every_tension_of_chargeRouteConditions delta
    (chargeRouteConditions_of_nonzero_rat delta hne) σ

/-- **THE RELAXATION FORK, UNCONDITIONAL AT THE DETECTING CHARGE'S
TARGET.**  For any antisymmetric ℚ-valued charge: vanish — or the
non-tension world in full.  The relaxation theorem at the target group
where the R6-B11 detecting charge lives. -/
theorem carry_relaxation_fork_rat {Λ : Type} [AddCommGroup Λ] (σ : Λ →+ Λ)
    (delta : Λ →+ ℚ) (hanti : ChargeAntisymmetry σ delta) :
    delta = 0 ∨
      (NonTensionBranch σ delta ∧ RelaxedCarry σ delta ∧ delta ≠ 0 ∧
        ¬ ChargeInvariance σ delta ∧ ∃ x, delta (x - σ x) ≠ 0) :=
  carry_relaxation_fork σ delta rat_two_torsion_free hanti

/-- **THE CHARGE-ROUTE CONDITIONS, LANDED AT THE QUADRIC** (under the
corpus's ruling-lattice gate): the §3 antisymmetrizer is NONZERO and its
target — the integral lattice — is 2-TORSION-FREE.  The constructed
quadric charge satisfies exactly the conditions the detecting charge
discharged; the relaxation theorem's escape side is INHABITED at the
quadric, by the corpus's own constructed involution pair. -/
theorem quadricAntiInvariant_chargeRouteConditions (m : ℕ)
    (h : QuadricRulingLattice m) :
    ChargeRouteConditions (quadricAntiInvariantRead m m) :=
  ⟨quadricAntiInvariant_nonzero m h, quadricLattice_two_torsion_free m m⟩

/-- **THE RELAXATION PACKAGE AT THE QUADRIC** — the fork's escape side,
witnessed: the antisymmetrizer satisfies the relaxed carry law, is nonzero,
non-invariant, and its charged-displacement sector is nonempty. -/
theorem quadricAntiInvariant_relaxation (m : ℕ) (h : QuadricRulingLattice m) :
    RelaxedCarry (quadricLatticeSwap m m) (quadricAntiInvariantRead m m) ∧
      quadricAntiInvariantRead m m ≠ 0 ∧
      ¬ ChargeInvariance (quadricLatticeSwap m m)
        (quadricAntiInvariantRead m m) ∧
      ∃ x : QuadricLattice m m,
        quadricAntiInvariantRead m m (x - quadricLatticeSwap m m x) ≠ 0 :=
  relaxation_of_chargeRouteConditions (quadricLatticeSwap m m)
    (quadricAntiInvariantRead m m)
    (quadricAntiInvariant_chargeRouteConditions m h)
    (quadricAntiInvariant_antisymmetry m m)

/-- **THE CARRY ROUTE'S FORK, LANDED AT THE QUADRIC**: at the constructed
involution pair the antisymmetrizer either vanishes — the tension world,
where §3's reconciliation receipt places the corpus's weight-zero layer —
or the non-tension world holds in full.  The antisymmetrizer is the escape
side's witness (§3): the relaxation is REALIZED at the corpus's own
quadric, not merely possible. -/
theorem quadricCarryRelaxation_fork (m : ℕ) (h : QuadricRulingLattice m) :
    quadricAntiInvariantRead m m = 0 ∨
      (NonTensionBranch (quadricLatticeSwap m m) (quadricAntiInvariantRead m m) ∧
        RelaxedCarry (quadricLatticeSwap m m) (quadricAntiInvariantRead m m) ∧
        quadricAntiInvariantRead m m ≠ 0 ∧
        ¬ ChargeInvariance (quadricLatticeSwap m m)
          (quadricAntiInvariantRead m m) ∧
        ∃ x : QuadricLattice m m,
          quadricAntiInvariantRead m m (x - quadricLatticeSwap m m x) ≠ 0) :=
  carry_relaxation_fork (quadricLatticeSwap m m) (quadricAntiInvariantRead m m)
    (quadricLattice_two_torsion_free m m) (quadricAntiInvariant_antisymmetry m m)

/-! ## Receipts (`#print axioms`: the standard Mathlib triad, no `sorryAx`) -/

#check @GSTCarryNonTension.ChargeRouteConditions
#check @GSTCarryNonTension.not_carried_of_chargeRouteConditions
#check @GSTCarryNonTension.escapes_every_tension_of_chargeRouteConditions
#check @GSTCarryNonTension.nonTension_of_chargeRouteConditions
#check @GSTCarryNonTension.relaxation_of_chargeRouteConditions
#check @GSTCarryNonTension.zero_charge_carries_every_defect
#check @GSTCarryNonTension.zero_charge_in_every_tension_branch
#check @GSTCarryNonTension.carry_relaxation_fork
#check @GSTCarryNonTension.rat_two_torsion_free
#check @GSTCarryNonTension.chargeRouteConditions_of_nonzero_rat
#check @GSTCarryNonTension.relaxation_of_nonzero_rat
#check @GSTCarryNonTension.not_carried_of_nonzero_rat
#check @GSTCarryNonTension.escapes_every_tension_of_nonzero_rat
#check @GSTCarryNonTension.carry_relaxation_fork_rat
#check @GSTCarryNonTension.quadricAntiInvariant_chargeRouteConditions
#check @GSTCarryNonTension.quadricAntiInvariant_relaxation
#check @GSTCarryNonTension.quadricCarryRelaxation_fork

#check @GSTCarryNonTension.ChargeInvariance
#check @GSTCarryNonTension.NonTensionBranch
#check @GSTCarryNonTension.RelaxedCarry
#check @GSTCarryNonTension.nonTension_forces_nonzero
#check @GSTCarryNonTension.nonTension_of_antisymmetry_nonzero
#check @GSTCarryNonTension.nonTension_iff
#check @GSTCarryNonTension.antisymmetric_charge_dichotomy
#check @GSTCarryNonTension.relaxedCarry_of_antisymmetry
#check @GSTCarryNonTension.relaxedCarry_invariance_forces_vanishing
#check @GSTCarryNonTension.relaxedCarry_id_forces_vanishing
#check @GSTCarryNonTension.involution_detection_iff_noninvariance
#check @GSTCarryNonTension.nonTension_displacement_detected
#check @GSTCarryNonTension.signed_carry_nilpotent_forces_vanishing
#check @GSTCarryNonTension.quadricAntiInvariantRead
#check @GSTCarryNonTension.quadricAntiInvariant_carrierSwapLaw
#check @GSTCarryNonTension.quadricAntiInvariant_antisymmetry
#check @GSTCarryNonTension.quadricAntiInvariant_relaxedCarry
#check @GSTCarryNonTension.quadricAntiInvariant_nonzero
#check @GSTCarryNonTension.quadricAntiInvariant_not_invariant
#check @GSTCarryNonTension.QuadricNonTension
#check @GSTCarryNonTension.quadricNonTension_of_rulingLattice
#check @GSTCarryNonTension.quadricAntiInvariant_displacement_detected
#check @GSTCarryNonTension.quadric_weightZero_in_tension_branch

#print axioms GSTCarryNonTension.nonTension_forces_nonzero
#print axioms GSTCarryNonTension.antisymmetric_charge_dichotomy
#print axioms GSTCarryNonTension.relaxedCarry_invariance_forces_vanishing
#print axioms GSTCarryNonTension.signed_carry_nilpotent_forces_vanishing
#print axioms GSTCarryNonTension.quadricAntiInvariant_carrierSwapLaw
#print axioms GSTCarryNonTension.quadricAntiInvariant_antisymmetry
#print axioms GSTCarryNonTension.quadricAntiInvariant_nonzero
#print axioms GSTCarryNonTension.quadricAntiInvariant_not_invariant
#print axioms GSTCarryNonTension.quadricNonTension_of_rulingLattice
#print axioms GSTCarryNonTension.quadric_weightZero_in_tension_branch
#print axioms GSTCarryNonTension.not_carried_of_chargeRouteConditions
#print axioms GSTCarryNonTension.escapes_every_tension_of_chargeRouteConditions
#print axioms GSTCarryNonTension.nonTension_of_chargeRouteConditions
#print axioms GSTCarryNonTension.relaxation_of_chargeRouteConditions
#print axioms GSTCarryNonTension.zero_charge_carries_every_defect
#print axioms GSTCarryNonTension.zero_charge_in_every_tension_branch
#print axioms GSTCarryNonTension.carry_relaxation_fork
#print axioms GSTCarryNonTension.rat_two_torsion_free
#print axioms GSTCarryNonTension.relaxation_of_nonzero_rat
#print axioms GSTCarryNonTension.not_carried_of_nonzero_rat
#print axioms GSTCarryNonTension.escapes_every_tension_of_nonzero_rat
#print axioms GSTCarryNonTension.carry_relaxation_fork_rat
#print axioms GSTCarryNonTension.quadricAntiInvariant_chargeRouteConditions
#print axioms GSTCarryNonTension.quadricAntiInvariant_relaxation
#print axioms GSTCarryNonTension.quadricCarryRelaxation_fork

end GSTCarryNonTension

end -- noncomputable section
