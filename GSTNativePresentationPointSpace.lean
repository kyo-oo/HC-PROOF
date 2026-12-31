import GSTNativeSubmersiveAnalyticChart
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.Homeomorph.Defs

/-! The actual complex algebra-map points of a genuine presentation are
exactly its polynomial solutions. The canonical pointwise evaluation
topology on these points agrees with the finite presentation topology. -/
noncomputable section
open MvPolynomial Topology Filter
namespace GSTNativePresentationPointSpace
open GSTNativeSubmersivePointMinor GSTNativeSubmersiveAnalyticChart

variable {ι σ A : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  [CommRing A] [Algebra ℂ A]
variable (P : Algebra.SubmersivePresentation ℂ A ι σ)

abbrev Solutions := {v : ι → ℂ // ∀ j, eval v (P.relation j) = 0}


def toSolution (e : A →ₐ[ℂ] ℂ) : Solutions P :=
  ⟨pointCoordinates P e, fun j => by rw [pointEval]; simp [P.aeval_val_relation]⟩

theorem solution_kernel (v : Solutions P) :
    RingHom.ker (aeval P.val : MvPolynomial ι ℂ →ₐ[ℂ] A).toRingHom ≤
    RingHom.ker (aeval v.1 : MvPolynomial ι ℂ →ₐ[ℂ] ℂ).toRingHom := by
  change RingHom.ker (aeval P.val) ≤ RingHom.ker (aeval v.1).toRingHom
  rw [← P.ker_eq_ker_aeval_val, ← P.span_range_relation_eq_ker]
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact RingHom.mem_ker.mpr (v.2 j)

def fromSolution (v : Solutions P) : A →ₐ[ℂ] ℂ :=
  AlgHom.liftOfSurjective (aeval P.val) P.aeval_val_surjective
    (aeval v.1) (solution_kernel P v)

@[simp] theorem fromSolution_aeval (v : Solutions P) (f : MvPolynomial ι ℂ) :
    fromSolution P v (aeval P.val f) = eval v.1 f := by
  exact AlgHom.liftOfSurjective_apply _ _ _ _ f

theorem to_from (v : Solutions P) : toSolution P (fromSolution P v) = v := by
  apply Subtype.ext
  funext i
  change fromSolution P v (P.val i) = v.1 i
  rw [← show (aeval P.val : MvPolynomial ι ℂ →ₐ[ℂ] A) (X i) = P.val i from aeval_X _ _,
    fromSolution_aeval, eval_X]

theorem from_to (e : A →ₐ[ℂ] ℂ) : fromSolution P (toSolution P e) = e := by
  apply AlgHom.ext
  intro x
  obtain ⟨f,rfl⟩ := P.aeval_val_surjective x
  rw [fromSolution_aeval]
  exact pointEval P e f

def pointEquiv : (A →ₐ[ℂ] ℂ) ≃ Solutions P where
  toFun := toSolution P
  invFun := fromSolution P
  left_inv := from_to P
  right_inv := to_from P

-- Alias for actual algebra maps; the canonical evaluation topology is scoped.
abbrev PointSpace (A : Type*) [CommRing A] [Algebra ℂ A] := A →ₐ[ℂ] ℂ

scoped instance : TopologicalSpace (PointSpace A) :=
  TopologicalSpace.induced (fun e : PointSpace A => (fun a : A => (e : A →ₐ[ℂ] ℂ) a)) inferInstance

def pointHomeomorph : PointSpace A ≃ₜ Solutions P where
  toEquiv := pointEquiv P
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i =>
      (continuous_apply (P.val i)).comp continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro a
    obtain ⟨f,rfl⟩ := P.aeval_val_surjective a
    change Continuous (fun v : Solutions P => fromSolution P v (aeval P.val f))
    simp only [fromSolution_aeval]
    exact (polynomial_contDiff f).continuous.comp continuous_subtype_val

#print axioms pointEquiv
#print axioms pointHomeomorph
end GSTNativePresentationPointSpace
