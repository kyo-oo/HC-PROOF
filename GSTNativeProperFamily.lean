import GSTNativeProperCutStep

/-! Successive proper rows on the original projective scheme. Each row
stays in its prescribed second-order congruence class along the whole
actual finite bank. Thus no spurious lower-grade component is needed to
encode a genuine branch. -/
noncomputable section
namespace GSTNativeProperFamily
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open GSTNativeLinearAxisChart GSTNativeHomogeneousCutGeneration
open GSTNativeProperCutStep GSTNativeActualMixedBranchBank
open GSTNativeGlobalProperCutAvoidance
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
universe u
variable {σ K : Type u} [Field K] [Infinite K] [Finite σ]
variable {X : Scheme.{u}} [IsNoetherian X]
variable (e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))) [IsClosedImmersion e]

/-- The original bank may lie at any fixed grade p. A lower-grade
generic point is necessarily outside its actual projective closure. -/
theorem lower_grade_outside_bank (S : Finset X) (p : ℕ)
    (hS : ∀ x∈S, Order.coheight x = p)
    (y : X) (hy : Order.coheight y < p) :
    e y ∉ closure ((fun x : X => e x) '' (S : Set X)) := by
  intro h
  have hh : y ∈ closure (S : Set X) := by
    rw [e.isClosedEmbedding.isEmbedding.closure_eq_preimage_closure_image]
    exact h
  rw [GSTNativeProjectiveBankGenerators.finite_bank_closure] at hh
  simp only [Set.mem_iUnion] at hh
  obtain ⟨x,hx,hxy⟩ := hh
  have hle : y ≤ x := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hxy)
  have hc := Order.coheight_anti hle
  rw [hS x hx] at hc
  exact (not_le_of_gt hy) hc

/-- Uniform degree: every original r-row family can be perturbed to a
proper-cut family with no point below grade r, keeping each normal row
fixed modulo the square of the actual homogeneous bank ideal. -/
theorem proper_family (f : X ⟶ Spec (.of K)) [Smooth f] (S : Finset X) (p : ℕ)
    (hS : ∀ x∈S, Order.coheight x = p) :
    let t := (fun x : X => e x) '' (S : Set X)
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ r ≤ p, ∀ F : Fin r → MvPolynomial σ K,
      (∀ i,(F i).IsHomogeneous N) →
      ∃ G : Fin r → MvPolynomial σ K,
        (∀ i,(G i).IsHomogeneous N) ∧
        (∀ i,G i-F i ∈ (ProjectiveSpectrum.vanishingIdeal t).toIdeal^2) ∧
        (∀ x∈globalCut e G, (r : ℕ∞) ≤ Order.coheight x) := by
  let t := (fun x : X => e x) '' (S : Set X)
  dsimp only
  obtain ⟨N₀,hN₀⟩ := square_degree_avoidance t
  refine ⟨N₀,?_⟩
  intro N hN r
  induction r with
  | zero =>
    intro hle F hF
    exact ⟨F,hF,fun i => by simp,fun x hx => by simp⟩
  | succ r ih =>
    intro hr F hF
    obtain ⟨G,hG,hpert,hlow⟩ := ih (by omega) (fun i => F i.succ) (fun i => hF i.succ)
    let Bk := mixedBank (supportIdeal e G)
    let z : Bk → PS (σ:=σ) (K:=K) := fun b => e b.val
    have hout (b : Bk) : z b ∉ closure t := by
      apply lower_grade_outside_bank e S p hS b.val
      have he := cut_generic_grade e f N r G hG hlow b.val b.property
      rw [he]
      exact_mod_cast (show r < p by omega)
    obtain ⟨W,hW,hm,hn⟩ := common_square_avoidance_at_degree t N (hN₀ N hN) z hout
    obtain ⟨c,hc⟩ := scalar_avoids (F 0) W z hn
    let H := F 0+MvPolynomial.C c*W
    have hH : H.IsHomogeneous N := by
      apply (hF 0).add
      simpa using (isHomogeneous_C σ c).mul hW
    have hpH : H-F 0 ∈ (ProjectiveSpectrum.vanishingIdeal t).toIdeal^2 := by
      have he : H-F 0 = MvPolynomial.C c*W := by unfold H; ring
      rw [he]; exact Ideal.mul_mem_left _ _ hm
    refine ⟨Fin.cons H G,?_,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hH
      · simpa using hG j
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hpH
      · simpa using hpert j
    · exact strict_extension e f N r G hG hlow H (fun y hy => hc ⟨y,hy⟩)

#print axioms lower_grade_outside_bank
#print axioms proper_family
end GSTNativeProperFamily
