import GSTNativeNonreducedMaskSaturation
import GSTNativeProjectionEquationBank
import GSTNativeActualFiniteProjection

/-! Local ideals on the actual scaled projection. Keep the first power
of each coordinate ratio, including at a nonreduced intersection. -/
noncomputable section
namespace GSTAstraProjection
open AlgebraicGeometry CategoryTheory MvPolynomial IsLocalRing
open GSTNativeLinearAxisChart GSTNativeActualPrimeBank
open GSTNativeEmbeddedLinearAxisPencil GSTNativeHomogeneousCutGeneration
open GSTNativeActualFiniteProjection GSTNativeScaledHomogeneousMap
open GSTNativeProjectionEquationBank
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
universe u
variable {σ τ K : Type u} [Field K]

section Ratio
variable {R : Type*} [CommRing R] (N : ℕ) (F : τ → MvPolynomial σ K)
  (hF : ∀ i, (F i).IsHomogeneous N) (r : MvPolynomial σ K →+* R)
  (k : τ) (hk : IsUnit (r (substitution F (MvPolynomial.X k))))

/-- Follow the exact degree-scaled chart hom used to glue the projection,
then read its fractions in a local ring where the denominator is a unit. -/
def pull : Chart (MvPolynomial.X (R:=K) k) →+* R :=
  let a := substitution F (MvPolynomial.X k)
  let g : Loc a →+* R := IsLocalization.Away.lift a (g:=r) hk
  let s : Chart (MvPolynomial.X (R:=K) k) →+* Chart a :=
    scaledAway (𝒜:=grade) (ℬ:=grade) N (substitution F)
      (fun h => substitution_scaled N F hF h) (MvPolynomial.X k)
  g.comp ((algebraMap (Chart a) (Loc a)).comp s)

theorem pull_ratio (i : τ) :
    r (F k) * pull N F hF r k hk (ratio _ (isHomogeneous_X K k) i) = r (F i) := by
  let a := substitution F (MvPolynomial.X k)
  let g : Loc a →+* R := IsLocalization.Away.lift a (g:=r) hk
  let s : Chart (MvPolynomial.X (R:=K) k) →+* Chart a :=
    scaledAway (𝒜:=grade) (ℬ:=grade) N (substitution F)
      (fun h => substitution_scaled N F hF h) (MvPolynomial.X k)
  have hg (v : MvPolynomial σ K) : g (algebraMap _ (Loc a) v) = r v :=
    IsLocalization.Away.lift_eq a (g:=r) hk v
  have eq : algebraMap _ (Loc a) a * (s (ratio _ (isHomogeneous_X K k) i)).val =
      algebraMap _ (Loc a) (substitution F (MvPolynomial.X i)) := by
    have e : algebraMap (MvPolynomial τ K) (Loc (MvPolynomial.X (R:=K) k)) (MvPolynomial.X k) *
        (ratio _ (isHomogeneous_X K k) i).val =
        algebraMap (MvPolynomial τ K) (Loc (MvPolynomial.X (R:=K) k)) (MvPolynomial.X i) := by
      rw [ratio_val,← mul_assoc]
      unfold invAxis
      rw [IsLocalization.Away.mul_invSelf,one_mul]
    have hp : Submonoid.powers (MvPolynomial.X (R:=K) k) ≤
        (Submonoid.powers a).comap (substitution F) := by
      rintro _ ⟨m,rfl⟩
      exact ⟨m,(map_pow _ _ _).symm⟩
    apply_fun IsLocalization.map (Loc a) (substitution F) hp at e
    rw [map_mul,IsLocalization.map_eq,IsLocalization.map_eq] at e
    unfold s scaledAway
    rw [val_scaledMap]
    exact e
  have he := congrArg g eq
  rw [map_mul,hg,hg] at he
  change r (F k) * g (s (ratio _ (isHomogeneous_X K k) i)).val = r (F i)
  have ea : a = F k := substitution_X F k
  exact (congrArg (fun y => r y * g (s (ratio _ (isHomogeneous_X K k) i)).val) ea.symm).trans
    (he.trans (congrArg r (substitution_X F i)))

def planeIdeal {ι : Type*} (j : ι → τ) : Ideal (Chart (MvPolynomial.X (R:=K) k)) :=
  Ideal.span (Set.range fun i => ratio _ (isHomogeneous_X K k) (j i))

theorem pull_plane {ι : Type*} (j : ι → τ) :
    (planeIdeal (K:=K) k j).map (pull N F hF r k hk) =
      Ideal.span (Set.range fun i => r (F (j i))) := by
  have hu : IsUnit (r (F k)) := by rw [← substitution_X F k]; exact hk
  obtain ⟨v,hv⟩ := hu.exists_left_inv
  rw [planeIdeal,Ideal.map_span,← Set.range_comp]
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨i,rfl⟩
    have he := congrArg (fun z => v * z) (pull_ratio N F hF r k hk (j i))
    rw [← mul_assoc,hv,one_mul] at he
    change pull N F hF r k hk (ratio _ (isHomogeneous_X K k) (j i)) ∈ _
    rw [he]
    exact (Ideal.span _).mul_mem_left _ (Ideal.subset_span ⟨i,rfl⟩)
  · rintro _ ⟨i,rfl⟩
    change r (F (j i)) ∈ _
    rw [← pull_ratio N F hF r k hk (j i)]
    exact (Ideal.span _).mul_mem_left _ (Ideal.subset_span ⟨i,rfl⟩)
end Ratio

#print axioms pull_ratio
#print axioms pull_plane

section Bank
open GSTNativeProperCutStep GSTNativeActualMixedBranchBank
open GSTNativeActualProperSimultaneousCut GSTNativeBasepointFreeExtension
variable {X : Scheme.{u}} (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
  (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
  (P : Ideal (embeddedA X e a)) [P.IsPrime]

def readAt : MvPolynomial σ K →+* Localization.AtPrime P :=
  (algebraMap _ (Localization.AtPrime P)).comp
    ((actualChartMap X e a ha).comp (chartEval a ha))

omit [IsClosedImmersion e] in
theorem readAt_eq (d : ℕ) (g : MvPolynomial σ K) (hg : g.IsHomogeneous d) :
    readAt e a ha P g = algebraMap _ (Localization.AtPrime P) (actualFrac X e a ha d g hg) := by
  simp only [readAt,RingHom.comp_apply,actualFrac,chartEval_homogeneous a ha d g hg]

omit [IsClosedImmersion e] in
/-- At every point of the original chart, each available denominator
gives exactly the same ideal as the original cut. No reduction, coheight
or transversality is needed for this identity. -/
theorem plane_at {ι : Type*} (N : ℕ) (F : τ → MvPolynomial σ K)
    (hF : ∀ i, (F i).IsHomogeneous N) (j : ι → τ)
    (G : ι → MvPolynomial σ K) (hG : ∀ i, (G i).IsHomogeneous N)
    (rows : ∀ i, F (j i) = G i) (k : τ)
    (hk : IsUnit (readAt e a ha P (substitution F (MvPolynomial.X k)))) :
    (planeIdeal (K:=K) k j).map (pull N F hF (readAt e a ha P) k hk) =
      (cutIdeal e a ha N G hG).map (algebraMap _ (Localization.AtPrime P)) := by
  rw [pull_plane,cutIdeal,Ideal.map_span,← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext i
  rw [rows i]
  exact readAt_eq e a ha P N (G i) (hG i)

theorem unit_coordinate (N : ℕ) (F : τ → MvPolynomial σ K)
    (hF : ∀ i, (F i).IsHomogeneous N)
    (hbf : ∀ x : X, ∃ i, F i ∉ (e x).asHomogeneousIdeal)
    (x : X) (hx : x ∈ embeddedU X e a) :
    let hU := (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e
    let Q := chartPrime hU ⟨x,hx⟩
    ∃ k, IsUnit (readAt e a ha Q (substitution F (MvPolynomial.X k))) := by
  let hU := (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e
  let Q := chartPrime hU ⟨x,hx⟩
  obtain ⟨k,hk⟩ := hbf x
  have ho : actualFrac X e a ha N (F k) (hF k) ∉ Q :=
    fun h => hk ((GSTNativeNormalizedGenerator.actual_frac_mem_prime_iff X e a ha hU
      x hx N (F k) (hF k)).mp h)
  refine ⟨k,?_⟩
  rw [substitution_X,readAt_eq e a ha Q N (F k) (hF k)]
  exact IsLocalization.map_units (M:=Q.primeCompl) (Localization.AtPrime Q)
    ⟨actualFrac X e a ha N (F k) (hF k),ho⟩
end Bank

open GSTNativeNonreducedMaskSaturation
open scoped BigOperators
section Masks
variable {R : Type*} [CommRing R] [IsNoetherianRing R]

/-- A branch of local length one admits a *single* denominator that
clears the full prime into the cut. The cut itself may have nilpotents. -/
theorem clear_prime (J P : Ideal R) [P.IsPrime]
    (h : J.map (algebraMap R (Localization.AtPrime P)) =
      maximalIdeal (Localization.AtPrime P)) :
    ∃ u : R, u ∉ P ∧ ∀ v ∈ P, u*v ∈ J := by
  classical
  obtain ⟨s,_,hs⟩ :=
    (IsNoetherian.noetherian (P : Submodule R R)).exists_span_finset_card_eq_spanFinrank
  have hclear (v : ↥s) : ∃ m : R, m ∉ P ∧ m * (v : R) ∈ J := by
    have hv : (v : R) ∈ P := by
      rw [← hs]
      exact Ideal.subset_span v.property
    have hl : algebraMap R (Localization.AtPrime P) (v : R) ∈
        J.map (algebraMap R (Localization.AtPrime P)) := by
      rw [h]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P _).mpr hv
    rw [IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl] at hl
    exact hl
  choose m hm using hclear
  let u := ∏ i, m i
  refine ⟨u,?_,?_⟩
  · intro hu
    obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hu
    exact (hm i).1 hi
  intro v hv
  have hv' : v ∈ Submodule.span R (s : Set R) := by
    change v ∈ Ideal.span (s : Set R)
    rw [hs]
    exact hv
  induction hv' using Submodule.span_induction with
  | mem w hw =>
    let i : ↥s := ⟨w,hw⟩
    obtain ⟨b,hb⟩ := (show m i ∣ u from Finset.dvd_prod_of_mem m (Finset.mem_univ i))
    rw [hb,mul_comm (m i),mul_assoc]
    exact J.mul_mem_left b (hm i).2
  | zero => rw [mul_zero]; exact J.zero_mem
  | add y z _ _ hy hz => rw [mul_add]; exact J.add_mem hy hz
  | smul c y _ hy =>
    rw [smul_eq_mul,mul_left_comm]
    exact J.mul_mem_left c hy

/-- One mask per bank point, chosen before the subset. Every later
sum cuts out the chosen intersection by one multiplication. -/
def Masks {B : Type*} (J : Ideal R) (P : B → Ideal R) : Prop :=
  ∃ u : B → R, ∀ T : Finset B,
    (∀ i, (∑ j ∈ T, u j) ∉ P i ↔ i ∈ T) ∧
    (∀ v : R, (∑ j ∈ T, u j)*v ∈ J ↔ ∀ i ∈ T, v ∈ P i) ∧
    (∀ v : R, v ∈ saturation J (∑ j ∈ T, u j) ↔ ∀ i ∈ T, v ∈ P i)

theorem exact_masks {B : Type*} (J : Ideal R) (P : B → Ideal R)
    [∀ i, (P i).IsPrime] (le : ∀ i, J ≤ P i)
    (sep : ∀ i j, i ≠ j → ¬ P i ≤ P j)
    (h : ∀ i, J.map (algebraMap R (Localization.AtPrime (P i))) =
      maximalIdeal (Localization.AtPrime (P i))) : Masks J P := by
  classical
  choose u hu using fun i => clear_prime J (P i) (h i)
  have cross (i j : B) (hne : i ≠ j) : u i ∈ P j := by
    obtain ⟨v,hv,hn⟩ := SetLike.not_le_iff_exists.mp (sep i j hne)
    exact ((show (P j).IsPrime from inferInstance).mem_or_mem
      (le j ((hu i).2 v hv))).resolve_right hn
  refine ⟨u,?_⟩
  intro T
  have live (i : B) : (∑ j ∈ T, u j) ∉ P i ↔ i ∈ T := by
    constructor
    · intro hnot
      by_contra hi
      exact hnot (Submodule.sum_mem (P i) fun j hj => cross j i (by rintro rfl; exact hi hj))
    · intro hi he
      rw [← Finset.sum_erase_add T u hi] at he
      have silent : (∑ j ∈ T.erase i, u j) ∈ P i :=
        Submodule.sum_mem (P i) fun j hj => cross j i (Finset.mem_erase.mp hj).1
      exact (hu i).1 (by simpa using (P i).sub_mem he silent)
  have push (v : R) (hv : ∀ i ∈ T, v ∈ P i) : (∑ j ∈ T, u j)*v ∈ J := by
    rw [Finset.sum_mul]
    exact Submodule.sum_mem J fun i hi => (hu i).2 v (hv i hi)
  refine ⟨live,fun v => ⟨?_,push v⟩,fun v => ⟨?_,?_⟩⟩
  · intro he i hi
    exact ((show (P i).IsPrime from inferInstance).mem_or_mem (le i he)).resolve_left
      ((live i).mpr hi)
  · intro he i hi
    obtain ⟨n,hn⟩ := (mem_saturation _ _ _).mp he
    have hp : (P i).IsPrime := inferInstance
    exact (hp.mem_or_mem (le i hn)).resolve_left fun hm =>
      (live i).mpr hi (hp.mem_of_pow_mem n hm)
  · intro hv
    exact (mem_saturation _ _ _).mpr ⟨1,by rw [pow_one]; exact push v hv⟩

#print axioms clear_prime
#print axioms exact_masks
end Masks

section Original
open GSTNativeProperCutStep GSTNativeActualMixedBranchBank
open GSTNativeActualProperSimultaneousCut GSTNativeBasepointFreeExtension
variable {S L : Type} [Field L] [CharZero L] [Infinite L] [Finite S]
variable {Y : Scheme.{0}} [IsNoetherian Y]
variable (m : Y ⟶ Proj (grade (σ:=S) (K:=L))) [IsClosedImmersion m]

/-- Simultaneous finite projection with the original branch receipts.
The map is fixed before the branch is chosen. Coordinate opens may vary
between points. The same local ideal is recovered on each such open. -/
theorem finite_branch_bank {B : Type*} [Fintype B] [DecidableEq B]
    (f : Y ⟶ Spec (.of L)) [Smooth f]
    (n p : ℕ) (hp : 0 < p) (hpn : p ≤ n)
    (hbound : ∀ y : Y, Order.coheight y ≤ n)
    (x : B → Y) (hx : Function.Injective x)
    (hgrade : ∀ b, Order.coheight (x b) = p) :
    ∃ a : MvPolynomial S L, ∃ ha : a.IsHomogeneous 1,
      ∃ hmem : ∀ b, x b ∈ embeddedU Y m a,
      ∃ N₀ : ℕ, ∀ N ≥ N₀,
        ∃ G : Fin p → MvPolynomial S L, ∃ hG : ∀ i,(G i).IsHomogeneous N,
        ∃ F : Fin (n+1) → MvPolynomial S L, ∃ hF : ∀ i,(F i).IsHomogeneous N,
        ∃ hbf : ∀ y : Y, ∃ i, F i ∉ (m y).asHomogeneousIdeal,
        ∃ j : Fin p → Fin (n+1),
          let π := projection m N F hF hbf
          let hU := (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage m
          let Q := fun b => chartPrime hU ⟨x b,hmem b⟩
          let J := cutIdeal m a ha N G hG
          Function.Injective j ∧ (∀ i, F (j i) = G i) ∧ IsFinite π ∧
          (fun y : Y => π y) ⁻¹' ProjectiveSpectrum.zeroLocus (targetGrade (τ:=Fin (n+1)) (K:=L))
            (Set.range (fun i => MvPolynomial.X (R:=L) (j i))) = globalCut m G ∧
          (∀ y ∈ mixedBank (supportIdeal m G), Order.coheight y = p) ∧
          Masks J Q ∧
          ∀ b, (∃ hxs : x b ∈ globalCut m G,
              (⟨x b,hxs⟩ : globalCut m G) ∈ genericPoints (globalCut m G)) ∧
            Q b ∈ J.minimalPrimes ∧
            ∃ k, ∃ hk : IsUnit (readAt m a ha (Q b) (substitution F (MvPolynomial.X k))),
              let I := (planeIdeal (K:=L) k j).map (pull N F hF (readAt m a ha (Q b)) k hk)
              I = J.map (algebraMap _ (Localization.AtPrime (Q b))) ∧
              I = maximalIdeal (Localization.AtPrime (Q b)) ∧
              Module.length (Localization.AtPrime (Q b)) ((Localization.AtPrime (Q b)) ⧸ I) = 1 := by
  obtain ⟨a,ha,hmem,N₀,bank⟩ := actual_projection_equation_bank m f n p hp hpn hbound x hx hgrade
  refine ⟨a,ha,hmem,max 1 N₀,?_⟩
  intro N hN
  obtain ⟨G,hG,branches,grades,F,hF,empty,j,hj,rows⟩ :=
    bank N ((le_max_right _ _).trans hN)
  have pos : 0 < N := (le_max_left 1 N₀).trans hN
  have hbf : ∀ y : Y, ∃ i, F i ∉ (m y).asHomogeneousIdeal := by
    intro y
    by_contra! h
    have hy : y ∈ globalCut m F := by
      change Set.range F ⊆ (m y).asHomogeneousIdeal
      rw [Set.range_subset_iff]
      exact h
    rw [empty] at hy
    exact hy
  refine ⟨G,hG,F,hF,hbf,j,hj,rows,projection_finite m N F hF hbf pos,?_,grades,?_,?_⟩
  · have h := projection_inverse_plane m N F hF hbf pos j
    rw [show (fun i => F (j i)) = G from funext rows] at h
    exact h
  · let U := embeddedU Y m a
    let hU : IsAffineOpen U := (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage m
    let Q : B → Ideal (embeddedA Y m a) := fun b => chartPrime hU ⟨x b,hmem b⟩
    letI : IsNoetherianRing Γ(Y,U) :=
      (GSTNativeSchemeLocalUnitPulse.nativeAffineScalar_properties f U hU).2
    letI : ∀ b, (Q b).IsPrime := fun b => (branches b).2.1.1.1
    apply exact_masks (cutIdeal m a ha N G hG) Q
      (fun b => (branches b).2.1.1.2) _ (fun b => (branches b).2.2.1)
    intro i l hil
    exact chartPrime_incomparable hU ⟨x i,hmem i⟩ ⟨x l,hmem l⟩ (hgrade i) (hgrade l)
      (fun h => hil (hx (congrArg Subtype.val h)))
  intro b
  let hU := (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage m
  let Q := chartPrime hU ⟨x b,hmem b⟩
  obtain ⟨generic,minimal,eq,len⟩ := branches b
  obtain ⟨k,hk⟩ := unit_coordinate m a ha N F hF hbf (x b) (hmem b)
  have he := plane_at m a ha Q N F hF j G hG rows k hk
  refine ⟨generic,minimal,k,hk,he,he.trans eq,?_⟩
  rw [he]
  exact len

#print axioms plane_at
#print axioms unit_coordinate
#print axioms finite_branch_bank
end Original
end GSTAstraProjection
