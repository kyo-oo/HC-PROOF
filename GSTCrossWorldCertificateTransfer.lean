import GSTUniversalChowRetractToTarget
import GSTClassicalHodgeRealizedCorrespondenceKrylovFinale

/-!
# GST CROSS-WORLD CERTIFICATE TRANSFER

The F1 fragment of the cross-world bridge (Wave 3, §D4): payload
transfer of an ACTUAL native codimension-p cycle on an arbitrary smooth
projective center X from a Krylov-cyclic realized-correspondence
certificate living on the stabilized rational middle world M.

Geometry of the bridge (every input is a genuine scheme-typed
certificate; no algebraicity on X is ever a premise):

* X is embedded as the exceptional center of a rational blowup host Y
  through `SchemeExceptionalCenterRetract` (exceptional Chow/Betti
  Gysin up, center recovery down, Betti left inverse, Hodge
  preservation up);
* Y is projectively stabilized to M = Y x P^r through
  `SchemeProjectiveMiddleStabilization` (Chow/Betti stabilization up,
  recovery down, Betti left inverse, Hodge preservation up), landing
  the degree 2(p+1+r) class EXACTLY in the middle cohomological degree
  of M.

F1 (`hodgeAtWeight_of_middle_cyclic_certificate`): if ONE realized
correspondence certificate on M is Krylov-cyclic in the middle weight,
then EVERY rational (p,p) Hodge class on X is the class of an actual
native codimension-p cycle on X.  The proof is the exact §D4 pipeline:
`RealizedCorrespondenceKrylovCertificate.exists_cycle` produces the
middle cycle, `preserveHodge` + `exceptionalPreservesHodge` transport
Hodge-ness up, and `algebraic_iff_rational_blowup_middle_class`
transports algebraicity back down.

F2 (transferred-orbit span): the two recovery Hodge-preservation laws
that are NOT fields of the records are stated as standalone
propositions (`CenterRecoverPreservesHodge`,
`BettiRecoverPreservesHodge`); the complete recovery composite
`middleRecoverBetti = centerRecoverBetti ∘ bettiRecover` and the
complete forward transport `centerStabilizeBetti = bettiStabilize ∘
exceptionalBetti` are packaged, with the left-inverse identity
`middleRecoverBetti (centerStabilizeBetti α) = α` proved from the two
record left inverses.  The transferred orbit
`transferredHodgeOrbit n = middleRecoverBetti ((C.hodgeOrbit n).1)`
then (a) lands in the genuine rational (p,p) fiber of X, (b) is the
cycle class of `nativeCenterFromRationalMiddleCycle E S
(C.nativeOrbit n)` — the explicit native X-cycle recovered from the
certificate's native middle orbit — and (c) SPANS the whole fiber of X
once the middle certificate is Krylov-cyclic.  The linear algebra of
(c): the span of the transferred orbit is the recovery image of the
span of the middle orbit, which is the recovery image of the middle
fiber; the middle fiber contains the forward-transported center fiber,
and recovery is the identity there by the two left inverses.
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
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTUniversalChowRetractToTarget

namespace GSTCrossWorldCertificateTransfer

variable {X Y M : SmoothProjectiveComplexScheme}
variable {HX : HodgeBigradedBettiData X}
variable {HY : HodgeBigradedBettiData Y}
variable {HM : HodgeBigradedBettiData M}
variable {p r : ℕ}

/-! ## F1: payload transfer from a cyclic middle certificate -/

/-- **CROSS-WORLD PAYLOAD TRANSFER (F1).**  One Krylov-cyclic realized
correspondence certificate on the stabilized rational middle world M
gives EVERY rational (p,p) Hodge class of the arbitrary smooth
projective center X an actual native codimension-p cycle
representative.  The exceptional-center certificate E and the
projective-stabilization certificate S are genuine geometric inputs;
no target algebraicity is assumed anywhere. -/
theorem hodgeAtWeight_of_middle_cyclic_certificate
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r))
    (hCyc : C.IsKrylovCyclic) :
    ∀ alpha : RationalSingularCohomology HX.analytification (2*p),
      alpha ∈ rationalHodgeSubspace (HX.hodgeBigrading p) →
        ∃ Z : codimensionCycles X.X p,
          HX.cycleClass p Z = alpha := by
  intro alpha halpha
  obtain ⟨Z, hZ⟩ := C.exists_cycle hCyc
    (S.bettiStabilize (E.exceptionalBetti alpha))
    (S.preserveHodge (E.exceptionalBetti alpha)
      (E.exceptionalPreservesHodge alpha halpha))
  refine (algebraic_iff_rational_blowup_middle_class E S alpha).mpr ?_
  exact ⟨Z, hZ⟩

#print axioms hodgeAtWeight_of_middle_cyclic_certificate

/-! ## F2: the two recovery Hodge laws and the transferred-orbit span -/

/-- New law 1 (NOT a record field): the exceptional center Betti
recovery, from the first exceptional degree of the rational blowup
host Y back down to the center X, preserves rational Hodge classes. -/
def CenterRecoverPreservesHodge
    (E : SchemeExceptionalCenterRetract X Y HX HY p) : Prop :=
  ∀ beta : RationalSingularCohomology HY.analytification (2*(p+1)),
    beta ∈ rationalHodgeSubspace (HY.hodgeBigrading (p+1)) →
      E.centerRecoverBetti beta ∈
        rationalHodgeSubspace (HX.hodgeBigrading p)

/-- New law 2 (NOT a record field): the projective Betti recovery,
from the stabilized middle world M back down to the blowup host Y,
preserves rational Hodge classes. -/
def BettiRecoverPreservesHodge
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r) : Prop :=
  ∀ gamma : RationalSingularCohomology HM.analytification (2*(p+1+r)),
    gamma ∈ rationalHodgeSubspace (HM.hodgeBigrading (p+1+r)) →
      S.bettiRecover gamma ∈
        rationalHodgeSubspace (HY.hodgeBigrading (p+1))

/-- The COMPLETE Betti recovery from the stabilized middle world M down
to the original center X: integrate over the projective factor, then
extract the exceptional center component. -/
noncomputable def middleRecoverBetti
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r) :
    RationalSingularCohomology HM.analytification (2*(p+1+r)) →ₗ[ℚ]
      RationalSingularCohomology HX.analytification (2*p) :=
  LinearMap.comp E.centerRecoverBetti S.bettiRecover

theorem middleRecoverBetti_apply
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (gamma : RationalSingularCohomology HM.analytification (2*(p+1+r))) :
    middleRecoverBetti E S gamma =
      E.centerRecoverBetti (S.bettiRecover gamma) := rfl

/-- The COMPLETE forward Hodge transport from the center X up to the
stabilized middle world M: exceptional Gysin into the blowup host,
then projective stabilization. -/
noncomputable def centerStabilizeBetti
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r) :
    RationalSingularCohomology HX.analytification (2*p) →ₗ[ℚ]
      RationalSingularCohomology HM.analytification (2*(p+1+r)) :=
  LinearMap.comp S.bettiStabilize E.exceptionalBetti

theorem centerStabilizeBetti_apply
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (alpha : RationalSingularCohomology HX.analytification (2*p)) :
    centerStabilizeBetti E S alpha =
      S.bettiStabilize (E.exceptionalBetti alpha) := rfl

/-- The complete recovery is a left inverse of the complete forward
transport — exactly the two record left inverses `bettiLeftInverse`
and `centerLeftInverseBetti` composed. -/
theorem middleRecover_centerStabilize
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (alpha : RationalSingularCohomology HX.analytification (2*p)) :
    middleRecoverBetti E S (centerStabilizeBetti E S alpha) = alpha := by
  rw [middleRecoverBetti_apply, centerStabilizeBetti_apply,
    S.bettiLeftInverse, E.centerLeftInverseBetti]

#print axioms middleRecoverBetti_apply
#print axioms centerStabilizeBetti_apply
#print axioms middleRecover_centerStabilize

/-- The TRANSFERRED ORBIT on the original center X: apply the complete
Betti recovery to the middle certificate's genuine Hodge orbit. -/
noncomputable def transferredHodgeOrbit
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r)) :
    Nat → RationalSingularCohomology HX.analytification (2*p) :=
  fun n => middleRecoverBetti E S (C.hodgeOrbit n).1

theorem transferredHodgeOrbit_apply
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r))
    (n : Nat) :
    transferredHodgeOrbit E S C n =
      E.centerRecoverBetti (S.bettiRecover ((C.hodgeOrbit n).1)) := rfl

/-- Under both recovery Hodge laws, the transferred orbit lands in the
genuine rational (p,p) Hodge fiber of the original center X. -/
theorem transferredHodgeOrbit_hodge
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (hE : CenterRecoverPreservesHodge E)
    (hS : BettiRecoverPreservesHodge S)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r))
    (n : Nat) :
    transferredHodgeOrbit E S C n ∈
      rationalHodgeSubspace (HX.hodgeBigrading p) :=
  hE (S.bettiRecover (C.hodgeOrbit n).1)
    (hS (C.hodgeOrbit n).1 (C.hodgeOrbit n).2)

/-- Every transferred orbit vector is the cycle class of the EXPLICIT
native codimension-p cycle on X recovered from the certificate's
native middle orbit — the concrete payload of the transfer. -/
theorem transferredHodgeOrbit_cycleClass
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r))
    (n : Nat) :
    transferredHodgeOrbit E S C n =
      HX.cycleClass p
        (nativeCenterFromRationalMiddleCycle E S (C.nativeOrbit n)) := by
  calc
    transferredHodgeOrbit E S C n =
      E.centerRecoverBetti (S.bettiRecover ((C.hodgeOrbit n).1)) :=
      transferredHodgeOrbit_apply E S C n
    _ = E.centerRecoverBetti
          (S.bettiRecover (HM.cycleClass (p+1+r) (C.nativeOrbit n))) := by
            rw [C.nativeOrbit_cycleClass n]
    _ = E.centerRecoverBetti
          (HY.cycleClass (p+1) (S.nativeRecover (C.nativeOrbit n))) := by
            rw [S.recoverNaturality]
    _ = HX.cycleClass p
          (E.centerRecoverNative (S.nativeRecover (C.nativeOrbit n))) := by
            rw [E.recoveryCycleClass]
    _ = HX.cycleClass p
          (nativeCenterFromRationalMiddleCycle E S (C.nativeOrbit n)) := rfl

#print axioms transferredHodgeOrbit_apply
#print axioms transferredHodgeOrbit_hodge
#print axioms transferredHodgeOrbit_cycleClass

/-- **TRANSFERRED-ORBIT SPAN (ambient form).**  The rational span of
the transferred orbit is the whole genuine rational (p,p) Hodge fiber
of the original center X.  One inclusion is the two recovery Hodge
laws; the other is the image-of-span computation: the span of the
transferred orbit is the recovery image of the middle fiber, the
middle fiber contains the forward-transported center fiber, and the
recovery is the identity there by the two record left inverses. -/
theorem transferred_orbit_span_eq_center_fiber
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (hE : CenterRecoverPreservesHodge E)
    (hS : BettiRecoverPreservesHodge S)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r))
    (hCyc : C.IsKrylovCyclic) :
    Submodule.span ℚ (Set.range (transferredHodgeOrbit E S C)) =
      rationalHodgeSubspace (HX.hodgeBigrading p) := by
  -- The middle certificate's cyclicity, ambient form: the span of the
  -- orbit classes is the whole middle fiber.
  have hcyc' : Submodule.span ℚ (Set.range fun n : Nat =>
      (⟨(C.hodgeOrbit n).1, (C.hodgeOrbit n).2⟩ :
        rationalHodgeSubspace (HM.hodgeBigrading (p+1+r)))) = ⊤ := hCyc
  have hAmb : Submodule.span ℚ
      (Set.range fun n : Nat => (C.hodgeOrbit n).1) =
      rationalHodgeSubspace (HM.hodgeBigrading (p+1+r)) :=
    (Submodule.span_range_subtype_eq_top_iff
      (p := rationalHodgeSubspace (HM.hodgeBigrading (p+1+r)))
      (s := fun n : Nat => (C.hodgeOrbit n).1)
      (fun n => (C.hodgeOrbit n).2)).mp hcyc'
  -- The transferred orbit is the pointwise recovery of the middle
  -- Hodge orbit, so its range is the recovery image of the middle
  -- orbit's range.
  have hrw : Set.range (transferredHodgeOrbit E S C) =
      (middleRecoverBetti E S) ''
        (Set.range fun n : Nat => (C.hodgeOrbit n).1) := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨(C.hodgeOrbit n).1, ⟨n, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
  have himg : Submodule.span ℚ (Set.range (transferredHodgeOrbit E S C)) =
      Submodule.map (middleRecoverBetti E S)
        (rationalHodgeSubspace (HM.hodgeBigrading (p+1+r))) := by
    rw [hrw, ← Submodule.map_span, hAmb]
  -- The center fiber embeds into the recovered image: forward-transport
  -- into the middle fiber (the two record Hodge laws), then recover by
  -- the composite left inverse.
  have hle : rationalHodgeSubspace (HX.hodgeBigrading p) ≤
      Submodule.map (middleRecoverBetti E S)
        (rationalHodgeSubspace (HM.hodgeBigrading (p+1+r))) := by
    intro x hx
    refine Submodule.mem_map.mpr ⟨centerStabilizeBetti E S x, ?_, ?_⟩
    · rw [centerStabilizeBetti_apply]
      exact S.preserveHodge (E.exceptionalBetti x)
        (E.exceptionalPreservesHodge x hx)
    · exact middleRecover_centerStabilize E S x
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨n, rfl⟩
    exact transferredHodgeOrbit_hodge E S hE hS C n
  · exact hle.trans (le_of_eq himg.symm)

/-- **TRANSFERRED-ORBIT SPAN (fiber form).**  Inside the genuine
rational (p,p) Hodge fiber of the original center X, the transferred
orbit spans everything: cyclicity of the middle certificate descends
verbatim along the two-step recovery. -/
theorem transferred_orbit_spans_center_fiber
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (hE : CenterRecoverPreservesHodge E)
    (hS : BettiRecoverPreservesHodge S)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r))
    (hCyc : C.IsKrylovCyclic) :
    Submodule.span ℚ (Set.range fun n : Nat =>
      (⟨transferredHodgeOrbit E S C n,
        transferredHodgeOrbit_hodge E S hE hS C n⟩ :
        ClassicalHodgeFiber X HX p)) = ⊤ :=
  (Submodule.span_range_subtype_eq_top_iff
    (p := rationalHodgeSubspace (HX.hodgeBigrading p))
    (s := transferredHodgeOrbit E S C)
    (fun n => transferredHodgeOrbit_hodge E S hE hS C n)).mpr
    (transferred_orbit_span_eq_center_fiber E S hE hS C hCyc)

#print axioms transferred_orbit_span_eq_center_fiber
#print axioms transferred_orbit_spans_center_fiber

#check CenterRecoverPreservesHodge
#check BettiRecoverPreservesHodge
#check middleRecoverBetti
#check centerStabilizeBetti
#check transferredHodgeOrbit
#check hodgeAtWeight_of_middle_cyclic_certificate
#check transferredHodgeOrbit_hodge
#check transferredHodgeOrbit_cycleClass
#check transferred_orbit_span_eq_center_fiber
#check transferred_orbit_spans_center_fiber

end GSTCrossWorldCertificateTransfer
