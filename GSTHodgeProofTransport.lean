import GSTHodgeProofSpine

/-! The GST orbit transport seam: an independently realized word and seed on
the original X, the source-to-target seed equation, fold intertwining, and
surjective readout. This file never asks for a Chow preimage of the target class.
It also does not supply those geometric inputs. -/

open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional

namespace GSTHodgeProofSpine

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}
variable {S : Type*} [AddCommGroup S] [Module ℚ S]

/-- Transport an existing GST source orbit to the target certificate. -/
theorem orbit_readout
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (T : Module.End ℚ S) (s : S)
    (f : S →ₗ[ℚ] ClassicalHodgeFiber V H p)
    (hseed : f s = C.seed)
    (hfold : ∀ x, f (T x) = C.hodgeOperator (f x)) :
    ∀ n : ℕ, f ((T ^ n) s) = C.hodgeOrbit n := by
  intro n
  induction n with
  | zero => simpa [RealizedCorrespondenceKrylovCertificate.hodgeOrbit] using hseed
  | succ n ih =>
      change f ((T ^ (n + 1)) s) = C.hodgeOperator (C.hodgeOrbit n)
      rw [pow_succ', Module.End.mul_apply, hfold, ih]

/-- A cyclic source only proves the target GST law when its readout is
surjective onto the SAME target fiber and conjugates the SAME realized word. -/
theorem isKrylovCyclic_of_GST_readout
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (T : Module.End ℚ S) (s : S)
    (f : S →ₗ[ℚ] ClassicalHodgeFiber V H p)
    (hseed : f s = C.seed)
    (hfold : ∀ x, f (T x) = C.hodgeOperator (f x))
    (honto : Function.Surjective f)
    (hspan : Submodule.span ℚ (Set.range fun n : ℕ => (T ^ n) s) = ⊤) :
    C.IsKrylovCyclic := by
  have heq : f '' (Set.range fun n : ℕ => (T ^ n) s) = Set.range C.hodgeOrbit := by
    ext y
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (orbit_readout C T s f hseed hfold n).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, ⟨n, rfl⟩, orbit_readout C T s f hseed hfold n⟩
  unfold RealizedCorrespondenceKrylovCertificate.IsKrylovCyclic
  rw [← heq, ← Submodule.map_span, hspan, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr honto

/-- One GST transport package at every codimension of the original X.
The source type may vary with the codimension; there is no twelve-cell rank cap. -/
structure GSTOrbitReadout (V : SmoothProjectiveComplexScheme)
    (H : HodgeBigradedBettiData V) (p : ℕ) where
  Source : Type
  [sourceAdd : AddCommGroup Source]
  [sourceModule : Module ℚ Source]
  fold : Module.End ℚ Source
  seed : Source
  target : RealizedCorrespondenceKrylovCertificate V H p
  readout : Source →ₗ[ℚ] ClassicalHodgeFiber V H p
  seed_compatible : readout seed = target.seed
  fold_compatible : ∀ x, readout (fold x) = target.hodgeOperator (readout x)
  onto : Function.Surjective readout
  spanning : Submodule.span ℚ (Set.range fun n : ℕ => (fold ^ n) seed) = ⊤

attribute [instance] GSTOrbitReadout.sourceAdd GSTOrbitReadout.sourceModule

theorem gst_of_readouts (R : ∀ p, GSTOrbitReadout V H p) :
    NativeGSTSingleFoldOrbitLaw V H := by
  intro p
  let D := R p
  exact ⟨D.target, isKrylovCyclic_of_GST_readout D.target D.fold D.seed D.readout
    D.seed_compatible D.fold_compatible D.onto D.spanning⟩

theorem stage2G_of_readouts (data : HodgeDataFamily)
    (R : ∀ V p, GSTOrbitReadout V (data V) p) :
    ∀ V, BigradedBettiHodgeStatement V (data V) :=
  stage2G_of_GST data (fun V => gst_of_readouts (R V))

#print axioms orbit_readout
#print axioms isKrylovCyclic_of_GST_readout
#print axioms stage2G_of_readouts

end GSTHodgeProofSpine
