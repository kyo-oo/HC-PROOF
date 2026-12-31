import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal

namespace GSTNativeCommonLinearAxis

open MvPolynomial
variable {K σ B : Type*} [Field K] [Infinite K] [Finite B]
attribute [local instance] MvPolynomial.gradedAlgebra

theorem common_linear_axis (P : B → Ideal (MvPolynomial σ K))
    (hP : ∀ b, ∃ i : σ, X i ∉ P b) :
    ∃ f : MvPolynomial σ K, f.IsHomogeneous 1 ∧ ∀ b, f ∉ P b := by
  let H := homogeneousSubmodule σ K 1
  let S (b : B) : Submodule K H :=
    ((P b).restrictScalars K).comap H.subtype
  have hS (b : B) : S b ≠ ⊤ := by
    obtain ⟨i, hi⟩ := hP b
    intro he
    let x : H := ⟨X i, isHomogeneous_X K i⟩
    have hx : x ∈ S b := by rw [he]; trivial
    exact hi hx
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top S hS
  exact ⟨x.val, x.property, hx⟩

theorem projective_point_variable_avoidance
    (P : ProjectiveSpectrum (homogeneousSubmodule σ K)) :
    ∃ i : σ, X i ∉ P.asHomogeneousIdeal.toIdeal := by
  by_contra! h
  apply P.not_irrelevant_le
  change (HomogeneousIdeal.irrelevant (homogeneousSubmodule σ K)).toIdeal ≤ _
  rw [HomogeneousIdeal.irrelevant_eq_span]
  refine Ideal.span_le.mpr ?_
  intro f hf
  simp only [Set.mem_iUnion] at hf
  obtain ⟨j,hj,hf⟩ := hf
  have hvars : idealOfVars σ K ≤ P.asHomogeneousIdeal.toIdeal :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr h)
  apply hvars
  have hpow : f ∈ idealOfVars σ K ^ 1 := by
    rw [mem_pow_idealOfVars_iff]
    intro x hx
    change f.IsHomogeneous j at hf
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def, hf (MvPolynomial.mem_support_iff.mp hx)]
    omega
  simpa using hpow

theorem projective_bank_common_linear_axis
    (P : B → ProjectiveSpectrum (homogeneousSubmodule σ K)) :
    ∃ f : MvPolynomial σ K, f.IsHomogeneous 1 ∧
      ∀ b, f ∉ (P b).asHomogeneousIdeal.toIdeal :=
  common_linear_axis (fun b => (P b).asHomogeneousIdeal.toIdeal)
    (fun b => projective_point_variable_avoidance (P b))

end GSTNativeCommonLinearAxis
#print axioms GSTNativeCommonLinearAxis.projective_bank_common_linear_axis
