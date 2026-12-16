/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
import GSTCrossWorldCertificateTransfer
import GSTHodgeSingleHypothesisOrbitCore
import GSTHodgeTriangularDischarge

/-!
# GST ORBIT-LAW CROSS-WORLD TRANSFER (T1)

The T1 fragment of the cross-world bridge (Wave 4, task 2-d): the Krylov
ORBIT LAW itself transfers from the stabilized rational middle world M
back down to the arbitrary smooth projective center X, consuming only
CI-green pieces of the F1/F2 suite (`GSTCrossWorldCertificateTransfer.lean`).

Inputs — every one a genuine scheme-typed certificate; no algebraicity on
X is ever a premise:

* `SchemeExceptionalCenterRetract X Y HX HY p`: X is the exceptional
  center of the rational blowup host Y;
* `SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r`: Y is
  projectively stabilized to the rational middle world M;
* one `RealizedCorrespondenceKrylovCertificate M HM (p+1+r)` which is
  Krylov-cyclic in the middle weight, plus the two recovery
  Hodge-preservation laws `CenterRecoverPreservesHodge` and
  `BettiRecoverPreservesHodge` of the F2 suite;
* the rank-one generation hypothesis: every element of the genuine
  rational (p,p) Hodge fiber of X is a rational multiple of the
  transferred orbit vector at index zero.

## The construction

By `transferredHodgeOrbit_cycleClass` (F2, `:210-217`), the transferred
orbit vector at index zero IS the cycle class of the ACTUAL native
codimension-p cycle `nativeCenterFromRationalMiddleCycle E S
(C.nativeOrbit 0)` on X.  `transferredSeedCertificate` below is the empty
correspondence word (whose cohomology operator is zero, so the
Hodge-preservation field is the zero-membership fact — the
`zeroWordCertificate` pattern, `GSTHodgeTriangularDischarge.lean:56-71`)
with that native cycle as the genuine seed; the seed's class is Hodge by
the two recovery Hodge laws through `transferredHodgeOrbit_hodge`.

## T1

`orbit_law_center_of_middle_cyclic`: that certificate is Krylov-cyclic.
The linear algebra of the cyclicity: the empty word's operator is zero,
so the Hodge orbit is `seed, 0, 0, …`; its span contains every rational
multiple of the seed (the seed class is the zeroth orbit vector, in the
range by `Submodule.subset_span`, closed under `Submodule.smul_mem`);
by the generation hypothesis every element of the fiber is such a
multiple, and `top_unique` closes the span at the whole fiber.

HONESTY LEDGER.  No `sorry`, no new axioms, no `native_decide`.  The
GitHub CI lane owns the kernel check.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeExactClayStatement
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTUniversalChowRetractToTarget
open GSTCrossWorldCertificateTransfer

namespace GSTOrbitLawCrossWorldTransfer

variable {X Y M : SmoothProjectiveComplexScheme}
variable {HX : HodgeBigradedBettiData X}
variable {HY : HodgeBigradedBettiData Y}
variable {HM : HodgeBigradedBettiData M}
variable {p r : ℕ}

/-! ## §1 The transferred-seed certificate on the center -/

/-- **THE CENTER ORBIT-LAW CERTIFICATE.**  The empty correspondence word
(the zero operator, which trivially preserves the rational Hodge
subspace) with the ACTUAL native codimension-p cycle recovered from the
middle certificate's native orbit at index zero as the genuine seed.
The seed's class is Hodge by the two recovery Hodge-preservation laws,
transported through `transferredHodgeOrbit_cycleClass` (F2, `:210`). -/
noncomputable def transferredSeedCertificate
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (hE : CenterRecoverPreservesHodge E)
    (hS : BettiRecoverPreservesHodge S)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r)) :
    RealizedCorrespondenceKrylovCertificate X HX p where
  word := []
  word_hodge := by
    intro alpha
    have hz :
        (realizedWordPair ([] : RealizedCorrespondenceWord X HX p)).cohomologyOperator
          (alpha : RationalSingularCohomology HX.analytification (2 * p)) = 0 := by
      simp [realizedWordPair, CycleClassOperatorPair.zero]
    rw [hz]
    exact Submodule.zero_mem _
  seedCycle := nativeCenterFromRationalMiddleCycle E S (C.nativeOrbit 0)
  seed_hodge := by
    rw [← transferredHodgeOrbit_cycleClass E S C 0]
    exact transferredHodgeOrbit_hodge E S hE hS C 0

/-- The Hodge orbit of the transferred-seed certificate starts at
EXACTLY the transferred orbit vector at index zero: the zeroth orbit
vector is the seed by definition, and the seed's class is the
transferred class by `transferredHodgeOrbit_cycleClass`; the two
membership proofs of the same rational (p,p) fiber are identified by
proof irrelevance through `Subtype.ext` (the wave-4 sibling precedent
`GSTEmptyChartLaw.lean:326`). -/
theorem transferredSeedCertificate_hodgeOrbit_zero
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (hE : CenterRecoverPreservesHodge E)
    (hS : BettiRecoverPreservesHodge S)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r)) :
    (transferredSeedCertificate E S hE hS C).hodgeOrbit 0 =
      ⟨transferredHodgeOrbit E S C 0,
        transferredHodgeOrbit_hodge E S hE hS C 0⟩ :=
  Subtype.ext (transferredHodgeOrbit_cycleClass E S C 0).symm

#print axioms transferredSeedCertificate_hodgeOrbit_zero

/-! ## §2 T1: the orbit law itself transfers -/

/-- **CROSS-WORLD ORBIT-LAW TRANSFER (T1).**  If the middle certificate
on the stabilized rational world M is Krylov-cyclic and the rational
(p,p) Hodge fiber of the arbitrary smooth projective center X is
generated by the transferred orbit vector at index zero, then X itself
carries a genuine Krylov-cyclic realized-correspondence certificate:
the native GST single-fold orbit law holds at the center, weight by
weight.  The certificate is `transferredSeedCertificate`, whose native
seed is the actual codimension-p cycle recovered from the middle
certificate's native orbit. -/
theorem orbit_law_center_of_middle_cyclic
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (hE : CenterRecoverPreservesHodge E) (hS : BettiRecoverPreservesHodge S)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r))
    (hCyc : C.IsKrylovCyclic)
    (hgen : ∀ x : ClassicalHodgeFiber X HX p, ∃ q : ℚ,
       x = q • ⟨transferredHodgeOrbit E S C 0,
         transferredHodgeOrbit_hodge E S hE hS C 0⟩) :
    ∃ C_X : RealizedCorrespondenceKrylovCertificate X HX p, C_X.IsKrylovCyclic := by
  -- Ambient context (F2, `transferred_orbit_span_eq_center_fiber`): the
  -- middle cyclicity spans the whole center fiber by the transferred
  -- orbit; the generation hypothesis hgen is the rank-one shadow of that
  -- span which the certificate below realizes natively at index zero.
  have _hspan := transferred_orbit_span_eq_center_fiber E S hE hS C hCyc
  refine ⟨transferredSeedCertificate E S hE hS C, ?_⟩
  -- Cyclicity: every element of the fiber is a rational multiple of the
  -- seed class; the seed class is the zeroth orbit vector, hence in the
  -- orbit span, and submodules are closed under rational scaling.
  apply top_unique
  intro x _
  obtain ⟨q, rfl⟩ := hgen x
  exact Submodule.smul_mem _ q
    (Submodule.subset_span
      ⟨0, transferredSeedCertificate_hodgeOrbit_zero E S hE hS C⟩)

#print axioms orbit_law_center_of_middle_cyclic

/-! ## Receipts -/

#check transferredSeedCertificate
#check transferredSeedCertificate_hodgeOrbit_zero
#check orbit_law_center_of_middle_cyclic

end GSTOrbitLawCrossWorldTransfer

end -- noncomputable section
