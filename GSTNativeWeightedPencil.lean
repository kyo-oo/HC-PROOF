import GSTNativePrimeJetBank
import GSTNativeWeightedUnitJet

/-! One genuine affine pencil yields simultaneous baseline and one
branch's width-two jump, with actual local units fixed across samples.
This is a finite bank local source theorem, not a residual Hodge
existence assumption. -/
namespace GSTNativeWeightedPencil
open GSTNativePrimeJetBank GSTNativeWeightedNormalPulse GSTNativeJacobianPulse
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {K R I D : Type*} [Field K] [CommRing R] [Algebra K R]
  [IsLocalRing R] [Fintype I] [DecidableEq I]

theorem normal_reads_weighted_det (x a : I → R) (w : I → ℕ)
    (δ : D → Derivation K R R) (sel : I → D)
    (hδ : ∀ i j, IsLocalRing.residue R (δ (sel i) (x j)) =
      if i=j then 1 else 0)
    (ha : ∀ j, IsLocalRing.residue R (a j) ≠ 0)
    (hw : ∀ j, ((w j+1 : ℕ) : IsLocalRing.ResidueField R) ≠ 0) :
    IsLocalRing.residue R (Matrix.of (fun i j : I =>
      a j*((w j+1:ℕ):R)*δ (sel i) (x j))).det ≠ 0 := by
  rw [(IsLocalRing.residue R).map_det]
  have he : (IsLocalRing.residue R).mapMatrix (Matrix.of (fun i j : I =>
      a j*((w j+1:ℕ):R)*δ (sel i) (x j))) =
      Matrix.diagonal (fun j : I => IsLocalRing.residue R (a j) *
        ((w j+1:ℕ):IsLocalRing.ResidueField R)) := by
    ext i j
    change IsLocalRing.residue R (a j*((w j+1:ℕ):R)*δ (sel i) (x j)) = _
    rw [map_mul,map_mul,map_natCast,hδ]
    by_cases h : i=j <;> simp [Matrix.diagonal_apply,h]
  rw [he,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (ha j) (hw j)

noncomputable def jumpWidth (i₀ : I) (c t : K) (j : I) : ℕ := by
  classical
  exact if t=c ∧ j=i₀ then 2 else 1

noncomputable def jumpCoeff (x : I → R) (i₀ : I) (c t : K) (j : I) : R := by
  classical
  exact if t ≠ c ∧ j=i₀ then x j + algebraMap K R (t-c) else 1

noncomputable def pencilModel (x : I → R) (i₀ : I) (c t : K) : R :=
  x i₀^3 + algebraMap K R (t-c) * x i₀^2 +
    ∑ j ∈ Finset.univ.erase i₀, x j^2

theorem pencilModel_weighted (x : I → R) (i₀ : I) (c t : K) :
    pencilModel x i₀ c t = ∑ j, jumpCoeff x i₀ c t j * x j^(jumpWidth i₀ c t j+1) := by
  classical
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i₀)]
  have hsum : (∑ j ∈ Finset.univ.erase i₀,
      jumpCoeff x i₀ c t j * x j^(jumpWidth i₀ c t j+1)) =
      ∑ j ∈ Finset.univ.erase i₀, x j^2 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    simp [jumpCoeff,jumpWidth,hne]
  rw [hsum]
  by_cases ht : t=c
  · subst t
    simp [pencilModel,jumpCoeff,jumpWidth,add_comm]
  · simp [pencilModel,jumpCoeff,jumpWidth,ht]
    ring

theorem jumpDepth (i₀ : I) (c t : K) :
    1 + ∑ j,(jumpWidth i₀ c t j-1) + 2 ≤ 4 := by
  classical
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i₀)]
  have hsum : (∑ j ∈ Finset.univ.erase i₀, (jumpWidth i₀ c t j-1))=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    simp [jumpWidth,hne]
  rw [hsum]
  by_cases ht : t=c <;> simp [jumpWidth,ht]

theorem weighted_pencil_sample (x : I → R) (i₀ : I) (c t : K)
    (δ : D → Derivation K R R) (sel : I → D)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hδ : ∀ i j, IsLocalRing.residue R (δ (sel i) (x j)) = if i=j then 1 else 0)
    (h₂ : (2 : IsLocalRing.ResidueField R) ≠ 0)
    (h₃ : (3 : IsLocalRing.ResidueField R) ≠ 0)
    (F u : R) (hu : IsUnit u)
    (hF : F-u*pencilModel x i₀ c t ∈ (IsLocalRing.maximalIdeal R)^4) :
    jacIdeal F (fun d => δ d F) = Ideal.span (Set.range fun j => x j^(jumpWidth i₀ c t j)) := by
  classical
  have hsmall := Ideal.pow_le_pow_right (I := IsLocalRing.maximalIdeal R) (jumpDepth i₀ c t)
  have hF' := hsmall hF
  rw [pencilModel_weighted] at hF'
  apply weighted_unit_jet F u x (jumpCoeff x i₀ c t) (jumpWidth i₀ c t) δ sel hx hu hF'
  apply normal_reads_weighted_det x _ _ δ sel hδ
  · intro j
    unfold jumpCoeff
    split_ifs with h
    · have hm : x j ∈ IsLocalRing.maximalIdeal R := by
        rw [←hx]
        exact Ideal.subset_span ⟨j,rfl⟩
      rw [map_add,(IsLocalRing.residue_eq_zero_iff _).mpr hm,zero_add]
      exact fun he => sub_ne_zero.mpr h.1 (((IsLocalRing.residue R).comp (algebraMap K R)).injective (by simpa using he))
    · simp
  · intro j
    unfold jumpWidth
    split_ifs with h
    · exact h₃
    · exact h₂


/-- The actual two-layer local quotient; the scalar multiplication map
from the residue field is the kernel of the reduced quotient map. -/
theorem two_layer_local_length (J : Ideal R) (z : R)
    (hle : J ≤ IsLocalRing.maximalIdeal R)
    (hm2 : (IsLocalRing.maximalIdeal R)^2 ≤ J)
    (hzm : z ∈ IsLocalRing.maximalIdeal R)
    (hzJ : z ∉ J)
    (hspan : IsLocalRing.maximalIdeal R ≤ J ⊔ Ideal.span {z}) :
    Module.length R (R ⧸ J) = 2 := by
  classical
  let m := IsLocalRing.maximalIdeal R
  let raw : R →ₗ[R] R ⧸ J := J.mkQ.comp (LinearMap.mul R R z)
  have hraw : m ≤ LinearMap.ker raw := by
    intro a ha
    change Ideal.Quotient.mk J (z*a) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hm2
    rw [pow_two]
    exact Ideal.mul_mem_mul hzm ha
  let f : R ⧸ m →ₗ[R] R ⧸ J := m.liftQ raw hraw
  let g : R ⧸ J →ₗ[R] R ⧸ m := J.liftQ m.mkQ (by rwa [Submodule.ker_mkQ])
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro a ha
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk J (z*r) = 0 at ha
    change Ideal.Quotient.mk m r = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    by_contra hn
    have hr : IsUnit r := by
      apply (IsLocalRing.residue_ne_zero_iff_isUnit r).mp
      intro h
      exact hn ((IsLocalRing.residue_eq_zero_iff r).mp h)
    obtain ⟨v,rfl⟩ := hr
    apply hzJ
    have hh := J.mul_mem_right (↑v⁻¹ : R) (Ideal.Quotient.eq_zero_iff_mem.mp ha)
    simpa [mul_assoc] using hh
  have hsurj : Function.Surjective g := by
    intro a
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨Ideal.Quotient.mk J r, rfl⟩
  have hex : Function.Exact f g := by
    intro a
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk m r = 0 ↔ _
    constructor
    · intro hr
      have hrm := Ideal.Quotient.eq_zero_iff_mem.mp hr
      obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp (hspan hrm)
      obtain ⟨k,hk⟩ := Ideal.mem_span_singleton'.mp ht
      refine ⟨Ideal.Quotient.mk m k,?_⟩
      change Ideal.Quotient.mk J (z*k) = Ideal.Quotient.mk J (s+t)
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hs,zero_add,← hk,mul_comm]
    · rintro ⟨y,hy⟩
      obtain ⟨k,rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk J (z*k) = Ideal.Quotient.mk J r at hy
      have h := Ideal.Quotient.eq.mp hy
      have hzkm : z*k ∈ m := m.mul_mem_right k hzm
      have hdiff : z*k-r ∈ m := hle h
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa using m.sub_mem hzkm hdiff)
  have hm : Module.length R (R ⧸ m) = 1 := by
    apply Module.length_eq_one_iff.mpr
    exact isSimpleModule_iff_quot_maximal.mpr ⟨m,inferInstance,⟨LinearEquiv.refl R _⟩⟩
  rw [Module.length_eq_add_of_exact f g hinj hsurj hex,hm]
  norm_num

/-- One widened normal axis has exact generic length two, without a
completion, using only actual normal derivative receipts. -/
theorem jump_length_two (x : I → R) (i₀ : I) (c : K)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (d : Derivation K R R)
    (hd : ∀ j, IsLocalRing.residue R (d (x j)) = if i₀=j then 1 else 0) :
    Module.length R (R ⧸ Ideal.span (Set.range fun j => x j^(jumpWidth i₀ c c j))) = 2 := by
  classical
  let w := jumpWidth i₀ c c
  let m := IsLocalRing.maximalIdeal R
  let J := Ideal.span (Set.range fun j => x j^w j)
  have hxm : ∀ j, x j ∈ m := by
    intro j
    change x j ∈ IsLocalRing.maximalIdeal R
    rw [←hx]
    exact Ideal.subset_span ⟨j,rfl⟩
  have hw₂ : w i₀ = 2 := by simp [w,jumpWidth]
  have hw₁ : ∀ j, j≠i₀ → w j = 1 := by simp [w,jumpWidth]
  have hJ : J≤m := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change x j^w j ∈ m
    by_cases hj : j=i₀
    · subst j
      rw [hw₂,pow_two]
      exact m.mul_mem_right _ (hxm i₀)
    · simpa [hw₁ j hj] using hxm j
  have hspan : m ≤ J ⊔ Ideal.span {x i₀} := by
    change IsLocalRing.maximalIdeal R ≤ J ⊔ Ideal.span {x i₀}
    rw [←hx]
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j=i₀
    · subst j
      exact (show Ideal.span {x i₀} ≤ J ⊔ Ideal.span {x i₀} from le_sup_right) (Ideal.subset_span (Set.mem_singleton _))
    · apply (show J ≤ J ⊔ Ideal.span {x i₀} from le_sup_left)
      have h : x j^w j ∈ J := Ideal.subset_span ⟨j,rfl⟩
      simpa [hw₁ j hj] using h
  have hdepth : 1+∑ j,(w j-1) = 2 := by
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i₀)]
    have hs : (∑ j ∈ Finset.univ.erase i₀, (w j-1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp [hw₁ j (Finset.mem_erase.mp hj).1]
    rw [hs,hw₂]
    decide
  have hm2 : m^2≤J := by
    have hr := GSTNativeBoxNilpotence.generated_axis_depth_any x w J
        (fun j => Ideal.subset_span ⟨j,rfl⟩)
    rw [hx,hdepth] at hr
    exact hr
  have hy : ∀ j, IsLocalRing.residue R (x j ^ w j) = 0 := by
    intro j
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    exact hJ (Ideal.subset_span ⟨j,rfl⟩)
  have hyd : ∀ j, IsLocalRing.residue R (d (x j^w j)) = 0 := by
    intro j
    by_cases hj : j=i₀
    · subst j
      rw [hw₂,pow_two,d.leibniz]
      simp only [smul_eq_mul,map_add,map_mul]
      rw [(IsLocalRing.residue_eq_zero_iff _).mpr (hxm i₀)]
      simp
    · rw [hw₁ _ hj,pow_one,hd]
      simp [Ne.symm hj]
  have hn : x i₀ ∉ J := by
    intro h
    obtain ⟨a,ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
    have he := congrArg (fun r => IsLocalRing.residue R (d r)) ha
    change IsLocalRing.residue R (d (∑ j,a j*x j^w j)) =
      IsLocalRing.residue R (d (x i₀)) at he
    rw [map_sum,map_sum,hd,if_pos rfl] at he
    have hs : (∑ j, IsLocalRing.residue R (d (a j*x j^w j))) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [d.leibniz]
      simp only [smul_eq_mul,map_add,map_mul,hy,hyd,mul_zero,zero_mul,zero_add]
    rw [hs] at he
    exact zero_ne_one he
  exact two_layer_local_length J (x i₀) hJ hm2 (hxm i₀) hn hspan

theorem pencil_sample_length (x : I → R) (i₀ : I) (c t : K)
    (δ : D → Derivation K R R) (sel : I → D)
    (hx : Ideal.span (Set.range x) = IsLocalRing.maximalIdeal R)
    (hδ : ∀ i j, IsLocalRing.residue R (δ (sel i) (x j)) = if i=j then 1 else 0)
    (h₂ : (2 : IsLocalRing.ResidueField R) ≠ 0)
    (h₃ : (3 : IsLocalRing.ResidueField R) ≠ 0)
    (F u : R) (hu : IsUnit u)
    (hF : F-u*pencilModel x i₀ c t ∈ (IsLocalRing.maximalIdeal R)^4) :
    Module.length R (R ⧸ jacIdeal F (fun d => δ d F)) =
      (if t=c then 2 else 1) := by
  classical
  rw [weighted_pencil_sample x i₀ c t δ sel hx hδ h₂ h₃ F u hu hF]
  by_cases ht : t=c
  · subst t
    rw [if_pos rfl]
    exact jump_length_two x i₀ c hx (δ (sel i₀)) (hδ i₀)
  · rw [if_neg ht]
    have he : (fun j => x j^(jumpWidth i₀ c t j)) = x := by
      funext j
      simp [jumpWidth,ht]
    rw [he,hx]
    apply Module.length_eq_one_iff.mpr
    exact isSimpleModule_iff_quot_maximal.mpr
      ⟨IsLocalRing.maximalIdeal R,inferInstance,⟨LinearEquiv.refl R _⟩⟩

section Actual
variable {A B : Type*} [CommRing A] [Algebra K A] [Fintype B] [DecidableEq B]

/-- The same affine pencil, with one fixed local unit at each actual
prime, has exactly the baseline maximal ideal away from its chosen
scalar and the width-two ideal at that scalar. -/
theorem actual_weighted_prime_pencil (P : B → Ideal A) [∀ b, (P b).IsPrime]
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i)
    (x : ∀ b, I → Localization.AtPrime (P b)) (i₀ : I) (c : B → K)
    {L : B → Type*}
    (δ : ∀ b, L b → Derivation K (Localization.AtPrime (P b)) (Localization.AtPrime (P b)))
    (sel : ∀ b, I → L b)
    (hx : ∀ b, Ideal.span (Set.range (x b)) = IsLocalRing.maximalIdeal (Localization.AtPrime (P b)))
    (hδ : ∀ b i j, IsLocalRing.residue (Localization.AtPrime (P b))
      (δ b (sel b i) (x b j)) = if i=j then 1 else 0)
    (h₂ : ∀ b, (2 : IsLocalRing.ResidueField (Localization.AtPrime (P b))) ≠ 0)
    (h₃ : ∀ b, (3 : IsLocalRing.ResidueField (Localization.AtPrime (P b))) ≠ 0) :
    ∃ U V : A, ∀ b, ∃ u : Localization.AtPrime (P b), IsUnit u ∧
      ∀ t : K,
        (algebraMap A (Localization.AtPrime (P b)) (U+algebraMap K A t*V) -
          u*pencilModel (x b) i₀ (c b) t ∈
          (IsLocalRing.maximalIdeal (Localization.AtPrime (P b)))^4) ∧
        jacIdeal (algebraMap A (Localization.AtPrime (P b)) (U+algebraMap K A t*V))
          (fun d => δ b d (algebraMap A (Localization.AtPrime (P b))
            (U+algebraMap K A t*V))) =
          Ideal.span (Set.range fun j => x b j ^ (jumpWidth i₀ (c b) t j)) := by
  classical
  let f : ∀ b, Localization.AtPrime (P b) := fun b => pencilModel (x b) i₀ (c b) 0
  let g : ∀ b, Localization.AtPrime (P b) := fun b => x b i₀ ^ 2
  obtain ⟨U,V,hUV⟩ := independent_localized_jet_pencil P hincomp f g 4
  refine ⟨U,V,?_⟩
  intro b
  obtain ⟨u,hu,huv⟩ := hUV b
  refine ⟨u,hu,?_⟩
  intro t
  have hmem := huv (algebraMap K A t)
  have he : f b + algebraMap A (Localization.AtPrime (P b)) (algebraMap K A t) * g b =
       pencilModel (x b) i₀ (c b) t := by
    dsimp [f,g,pencilModel]
    rw [← IsScalarTower.algebraMap_apply K A (Localization.AtPrime (P b))]
    simp only [zero_sub,map_neg,map_zero,map_sub]
    ring
  rw [he] at hmem
  exact ⟨hmem,weighted_pencil_sample (x b) i₀ (c b) t (δ b) (sel b) (hx b)
    (hδ b) (h₂ b) (h₃ b) _ u hu hmem⟩

/-- Exact generic component multiplicity jump in a genuine affine pencil. -/
theorem actual_weighted_prime_pencil_lengths (P : B → Ideal A) [∀ b, (P b).IsPrime]
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i)
    (x : ∀ b, I → Localization.AtPrime (P b)) (i₀ : I) (c : B → K)
    {L : B → Type*}
    (δ : ∀ b, L b → Derivation K (Localization.AtPrime (P b)) (Localization.AtPrime (P b)))
    (sel : ∀ b, I → L b)
    (hx : ∀ b, Ideal.span (Set.range (x b)) = IsLocalRing.maximalIdeal (Localization.AtPrime (P b)))
    (hδ : ∀ b i j, IsLocalRing.residue (Localization.AtPrime (P b))
      (δ b (sel b i) (x b j)) = if i=j then 1 else 0)
    (h₂ : ∀ b, (2 : IsLocalRing.ResidueField (Localization.AtPrime (P b))) ≠ 0)
    (h₃ : ∀ b, (3 : IsLocalRing.ResidueField (Localization.AtPrime (P b))) ≠ 0) :
    ∃ U V : A, ∀ b t, Module.length (Localization.AtPrime (P b))
      ((Localization.AtPrime (P b)) ⧸
        jacIdeal (algebraMap A (Localization.AtPrime (P b)) (U+algebraMap K A t*V))
          (fun d => δ b d (algebraMap A (Localization.AtPrime (P b))
            (U+algebraMap K A t*V)))) = if t=c b then 2 else 1 := by
  classical
  obtain ⟨U,V,h⟩ := actual_weighted_prime_pencil P hincomp x i₀ c δ sel hx hδ h₂ h₃
  refine ⟨U,V,?_⟩
  intro b t
  obtain ⟨u,hu,hmem⟩ := h b
  exact pencil_sample_length (x b) i₀ (c b) t (δ b) (sel b) (hx b)
    (hδ b) (h₂ b) (h₃ b) _ u hu (hmem t).1

end Actual
end GSTNativeWeightedPencil

#print axioms GSTNativeWeightedPencil.actual_weighted_prime_pencil
#print axioms GSTNativeWeightedPencil.actual_weighted_prime_pencil_lengths
