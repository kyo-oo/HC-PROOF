import GSTNativeProjectiveBankGenerators
import GSTNativeCommonLinearAxis
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic

/-! Actual simultaneous degree-N perturbations preserving the first normal
jet along a closed bank and avoiding any finite set of outside generic
points. This is the geometric scalar selection step in proper-cut construction. -/
noncomputable section
namespace GSTNativeGlobalProperCutAvoidance
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ K B : Type*} [Finite σ] [Field K] [Infinite K] [Finite B]
abbrev grade := MvPolynomial.homogeneousSubmodule σ K
abbrev PS := ProjectiveSpectrum (grade (σ:=σ) (K:=K))

theorem square_degree_avoidance (t : Set (PS (σ:=σ) (K:=K))) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ z : PS (σ:=σ) (K:=K), z ∉ closure t →
      ∃ f : MvPolynomial σ K, f.IsHomogeneous N ∧
        f ∈ (ProjectiveSpectrum.vanishingIdeal t).toIdeal^2 ∧
        f ∉ z.asHomogeneousIdeal.toIdeal := by
  classical
  obtain ⟨s,hs,hgen⟩ := GSTNativeProjectiveBankGenerators.projective_bank_generators t
  choose degree hdegree using hgen.1
  let d : MvPolynomial σ K → ℕ := fun f => if hf : f ∈ s then degree f hf else 0
  let N₀ := s.sup (fun f => 2*d f)
  refine ⟨N₀,?_⟩
  intro N hN z hz
  have hn : z ∉ ProjectiveSpectrum.zeroLocus _ (s : Set (MvPolynomial σ K)) := by
    rwa [hgen.2]
  have hex : ∃ g ∈ s, g ∉ z.asHomogeneousIdeal.toIdeal := by
    by_contra! h
    apply hn
    exact (ProjectiveSpectrum.mem_zeroLocus _ _ _).2 h
  obtain ⟨g,hgs,hgz⟩ := hex
  obtain ⟨i,hi⟩ := GSTNativeCommonLinearAxis.projective_point_variable_avoidance z
  have hd : g.IsHomogeneous (d g) := by simpa [d,hgs] using hdegree g hgs
  have hle : 2*d g ≤ N := (Finset.le_sup (f:=fun f => 2*d f) hgs).trans hN
  let f := g^2*(X i)^(N-2*d g)
  refine ⟨f,?_,?_,?_⟩
  · unfold f
    convert (hd.pow 2).mul (isHomogeneous_X_pow i (N-2*d g)) using 1 <;> omega
  · have hg : g ∈ (ProjectiveSpectrum.vanishingIdeal t).toIdeal := by
      rw [← hs]
      exact Ideal.subset_span hgs
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hg 2)
  · have hp : z.asHomogeneousIdeal.toIdeal.IsPrime := z.isPrime
    intro hf
    rcases hp.mem_or_mem hf with h | h
    · exact hgz ((Ideal.IsPrime.mem_of_pow_mem hp 2 h))
    · exact hi ((Ideal.IsPrime.mem_of_pow_mem hp _ h))

/-- For an entire finite outside component bank, one common perturbation
can be selected. The points are genuine homogeneous prime points. -/
theorem common_square_avoidance_at_degree (t : Set (PS (σ:=σ) (K:=K))) (N : ℕ)
    (hex : ∀ z : PS (σ:=σ) (K:=K), z ∉ closure t →
      ∃ f : MvPolynomial σ K, f.IsHomogeneous N ∧
        f ∈ (ProjectiveSpectrum.vanishingIdeal t).toIdeal^2 ∧
        f ∉ z.asHomogeneousIdeal.toIdeal)
    (z : B → PS (σ:=σ) (K:=K)) (hz : ∀ b,z b ∉ closure t) :
    ∃ f : MvPolynomial σ K, f.IsHomogeneous N ∧
      f ∈ (ProjectiveSpectrum.vanishingIdeal t).toIdeal^2 ∧
      ∀ b, f ∉ (z b).asHomogeneousIdeal.toIdeal := by
  let V : Submodule K (MvPolynomial σ K) :=
    (homogeneousSubmodule σ K N) ⊓
      (((ProjectiveSpectrum.vanishingIdeal t).toIdeal^2).restrictScalars K)
  let Q (b : B) : Submodule K V :=
    (((z b).asHomogeneousIdeal.toIdeal).restrictScalars K).comap V.subtype
  have hQ (b : B) : Q b ≠ ⊤ := by
    obtain ⟨f,hf,hm,hn⟩ := hex (z b) (hz b)
    let v : V := ⟨f,hf,hm⟩
    intro he
    have hv : v ∈ Q b := by rw [he]; trivial
    exact hn hv
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top Q hQ
  exact ⟨v.val,v.property.1,v.property.2,hv⟩

theorem common_square_avoidance (t : Set (PS (σ:=σ) (K:=K))) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ z : B → PS (σ:=σ) (K:=K),
      (∀ b,z b ∉ closure t) →
      ∃ f : MvPolynomial σ K, f.IsHomogeneous N ∧
        f ∈ (ProjectiveSpectrum.vanishingIdeal t).toIdeal^2 ∧
        ∀ b, f ∉ (z b).asHomogeneousIdeal.toIdeal := by
  obtain ⟨N₀,hN₀⟩ := square_degree_avoidance t
  exact ⟨N₀,fun N hN => common_square_avoidance_at_degree t N (hN₀ N hN)⟩

/-- One scalar perturbation simultaneously avoids all finitely many
unwanted generic points while retaining the prescribed second-order bank. -/
theorem scalar_avoids (F G : MvPolynomial σ K)
    (z : B → PS (σ:=σ) (K:=K))
    (hG : ∀ b, G ∉ (z b).asHomogeneousIdeal.toIdeal) :
    ∃ c : K, ∀ b, F+C c*G ∉ (z b).asHomogeneousIdeal.toIdeal := by
  let Bad (b : B) : Set K :=
    {c | F+C c*G ∈ (z b).asHomogeneousIdeal.toIdeal}
  have hfin (b : B) : (Bad b).Finite := by
    apply Set.Subsingleton.finite
    intro x hx y hy
    by_contra hxy
    let P := (z b).asHomogeneousIdeal.toIdeal
    have hh : C (x-y)*G ∈ P := by
      have h := P.sub_mem hx hy
      convert h using 1
      rw [map_sub]
      ring
    have hu : IsUnit (C (x-y) : MvPolynomial σ K) :=
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hxy)).map C
    exact hG b ((Ideal.unit_mul_mem_iff_mem _ hu).mp hh)
  obtain ⟨c,hc⟩ := (Set.finite_iUnion hfin).exists_notMem
  exact ⟨c,fun b hb => hc (Set.mem_iUnion.mpr ⟨b,hb⟩)⟩

theorem perturb_proper (t : Set (PS (σ:=σ) (K:=K))) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ z : B → PS (σ:=σ) (K:=K),
      (∀ b,z b ∉ closure t) → ∀ F : MvPolynomial σ K, F.IsHomogeneous N →
      ∃ H : MvPolynomial σ K, H.IsHomogeneous N ∧
        H-F ∈ (ProjectiveSpectrum.vanishingIdeal t).toIdeal^2 ∧
        ∀ b,H ∉ (z b).asHomogeneousIdeal.toIdeal := by
  obtain ⟨N₀,hN₀⟩ := common_square_avoidance (B:=B) t
  refine ⟨N₀,?_⟩
  intro N hN z hz F hF
  obtain ⟨G,hG,hm,hn⟩ := hN₀ N hN z hz
  obtain ⟨c,hc⟩ := scalar_avoids F G z hn
  refine ⟨F+C c*G,?_,?_,hc⟩
  · apply hF.add
    simpa using (isHomogeneous_C σ c).mul hG
  · have he : F+C c*G-F = C c*G := by ring
    rw [he]
    exact Ideal.mul_mem_left _ _ hm

#print axioms common_square_avoidance_at_degree
#print axioms perturb_proper
#print axioms scalar_avoids
#print axioms square_degree_avoidance
#print axioms common_square_avoidance
end GSTNativeGlobalProperCutAvoidance
