import GSTNativeConicExchange
import GSTNativeContactExchangePotential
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
    have ev : (s (ratio _ (isHomogeneous_X K k) i)).val =
        IsLocalization.map (Loc a) (substitution F) hp (ratio _ (isHomogeneous_X K k) i).val :=
      val_scaledMap (𝒜:=grade) (ℬ:=grade) N (substitution F)
        (fun h => substitution_scaled N F hF h) hp (ratio _ (isHomogeneous_X K k) i)
    exact (congrArg (fun z : Loc a => algebraMap _ (Loc a) a * z) ev).trans e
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
    rw [hs]
    exact hv
  clear hv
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


section Global
variable {X : Scheme.{u}} (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
  (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)

/-- Homogenize the one-step selectors simultaneously. The original cut
and these polynomials are fixed before choosing any subset. Closure is
taken in X, so the selected components extend outside the affine axis. -/
theorem homogeneous_masks {B ι : Type*} [Fintype B]
    (x : B → X) (hx : ∀ b, x b ∈ embeddedU X e a)
    (N : ℕ) (G : ι → MvPolynomial σ K) (hG : ∀ i,(G i).IsHomogeneous N)
    (hc : ∀ b, x b ∈ globalCut e G)
    (mask : Masks (cutIdeal e a ha N G hG) (fun b => chartPrime
      ((Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e) ⟨x b,hx b⟩)) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀,
      ∃ H : B → MvPolynomial σ K, (∀ b, (H b).IsHomogeneous D) ∧
        ∀ T : Finset B,
          closure {y : X | y ∈ globalCut e G ∧ y ∈ embeddedU X e a ∧
            (∑ b ∈ T, H b) ∉ (e y).asHomogeneousIdeal} =
          ⋃ b ∈ T, closure ({x b} : Set X) := by
  classical
  let U := embeddedU X e a
  let hU : IsAffineOpen U := (Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e
  let P := fun b => chartPrime hU ⟨x b,hx b⟩
  let J := cutIdeal e a ha N G hG
  obtain ⟨u,hu⟩ := mask
  obtain ⟨D₀,liftH⟩ := actual_homogeneous_family e a ha u
  refine ⟨D₀,?_⟩
  intro D hD
  obtain ⟨H,hH,values⟩ := liftH D hD
  refine ⟨H,hH,?_⟩
  intro T
  have hsum : (∑ b ∈ T, H b).IsHomogeneous D := by
    apply MvPolynomial.IsHomogeneous.sum
    exact fun b _ => hH b
  have eval_sum : actualFrac X e a ha D (∑ b ∈ T, H b) hsum = ∑ b ∈ T,u b := by
    rw [actualFrac,← chartEval_homogeneous a ha D _ hsum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [chartEval_homogeneous a ha D _ (hH b)]
    exact values b
  have test (y : X) (hy : y ∈ U) :
      (∑ b ∈ T, u b) ∈ chartPrime hU ⟨y,hy⟩ ↔
      (∑ b ∈ T, H b) ∈ (e y).asHomogeneousIdeal := by
    rw [← eval_sum]
    exact GSTNativeNormalizedGenerator.actual_frac_mem_prime_iff X e a ha hU y hy D _ hsum
  apply le_antisymm
  · apply closure_minimal _ (isClosed_biUnion_finset (fun _ _ => isClosed_closure))
    rintro y ⟨hy,hyU,havoid⟩
    let Q := chartPrime hU ⟨y,hyU⟩
    have le : J ≤ Q := (globalCut_chart_iff e a ha N G hG ⟨y,hyU⟩).mp hy
    have someLive : ∃ i ∈ T, u i ∉ Q := by
      by_contra! dead
      exact havoid ((test y hyU).mp (Submodule.sum_mem Q dead))
    obtain ⟨i,hi,hunit⟩ := someLive
    have hle : P i ≤ Q := by
      intro v hv
      have hprod : u i * v ∈ J := by
        simpa only [Finset.sum_singleton] using
          ((hu {i}).2.1 v).mpr (by simpa using hv)
      exact ((show Q.IsPrime from inferInstance).mem_or_mem (le hprod)).resolve_left hunit
    have sp := (PrimeSpectrum.le_iff_specializes (hU.primeIdealOf ⟨x i,hx i⟩)
      (hU.primeIdealOf ⟨y,hyU⟩)).mp hle
    have rel : x i ⤳ y := by
      simpa only [hU.fromSpec_primeIdealOf] using sp.map hU.fromSpec.continuous
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,specializes_iff_mem_closure.mp rel⟩⟩
  · apply Set.iUnion_subset
    intro b
    apply Set.iUnion_subset
    intro hb
    apply closure_mono
    exact Set.singleton_subset_iff.mpr ⟨hc b,hx b,
      fun h => ((hu T).1 b).mpr hb ((test (x b) (hx b)).mpr h)⟩

#print axioms homogeneous_masks
end Global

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
          (Masks J Q ∧
          (∃ D₀ : ℕ, ∀ D ≥ D₀,
            ∃ H : B → MvPolynomial S L, (∀ b, (H b).IsHomogeneous D) ∧
              ∀ T : Finset B,
                closure {y : Y | y ∈ globalCut m G ∧ y ∈ embeddedU Y m a ∧
                  (∑ b ∈ T, H b) ∉ (m y).asHomogeneousIdeal} =
                ⋃ b ∈ T, closure ({x b} : Set Y))) ∧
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
    have masks : Masks (cutIdeal m a ha N G hG) Q := by
      apply exact_masks (cutIdeal m a ha N G hG) Q
        (fun b => (branches b).2.1.1.2) _ (fun b => (branches b).2.2.1)
      intro i l hil
      exact chartPrime_incomparable hU ⟨x i,hmem i⟩ ⟨x l,hmem l⟩ (hgrade i) (hgrade l)
        (fun h => hil (hx (congrArg Subtype.val h)))
    have hc (b : B) : x b ∈ globalCut m G := by
      obtain ⟨h,_⟩ := (branches b).1
      exact h
    exact ⟨masks,homogeneous_masks m a ha x hmem N G hG hc masks⟩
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

section Exchange
open GSTNativeContactExchangePotential
variable {B E : Type*} [Fintype B] [Fintype E] [DecidableEq B]
  (src dst : E → B) (w : E → ℚ)

/-- Only edges carrying positive contact weight can transport a return. -/
def returnsTo (b c : B) : Prop :=
  Relation.ReflTransGen (fun i j => ∃ e, src e = i ∧ dst e = j ∧ 0 < w e) b c

/-- The endpoint supplies the selector. No potential is given. If all
component reads vanish, every positive edge must have a positive return. -/
theorem return_or_flux (e₀ : E) (hw : ∀ e, 0 ≤ w e) (hw₀ : 0 < w e₀)
    (D : ℚ) (m q : B → ℚ)
    (cal : ∀ b, divg src dst w b = D * m b * q b) :
    returnsTo src dst w (dst e₀) (src e₀) ∨
    ∃ T : Finset B,
      (∀ b, b ∈ T ↔ returnsTo src dst w (dst e₀) b) ∧
      0 < ∑ b ∈ T, D * m b * q b ∧ ∃ b ∈ T, q b ≠ 0 := by
  classical
  by_cases ret : returnsTo src dst w (dst e₀) (src e₀)
  · exact Or.inl ret
  right
  let T := Finset.univ.filter (returnsTo src dst w (dst e₀))
  have reach (b : B) : b ∈ T ↔ returnsTo src dst w (dst e₀) b := by
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  have hd : dst e₀ ∈ T := (reach _).mpr Relation.ReflTransGen.refl
  have hs : src e₀ ∉ T := fun h => ret ((reach _).mp h)
  let L : B → ℚ := fun i => if i ∈ T then 1 else 0
  have flow (e : E) : 0 ≤ w e * (L (dst e) - L (src e)) := by
    rcases (hw e).eq_or_lt with he | he
    · rw [← he,zero_mul]
    apply mul_nonneg (hw e)
    by_cases hi : src e ∈ T
    · have hj : dst e ∈ T :=
        (reach _).mpr (Relation.ReflTransGen.tail ((reach _).mp hi) ⟨e,rfl,rfl,he⟩)
      simp [L,hi,hj]
    by_cases hj : dst e ∈ T <;> simp [L,hi,hj]
  have strict : 0 < w e₀ * (L (dst e₀) - L (src e₀)) := by
    simpa [L,hd,hs] using hw₀
  have pos : 0 < ∑ e, w e * (L (dst e) - L (src e)) :=
    Finset.sum_pos' (fun e _ => flow e) ⟨e₀,Finset.mem_univ _,strict⟩
  rw [← potential_flux src dst w L] at pos
  have total : 0 < ∑ b ∈ T, D * m b * q b := by
    have eq : (∑ b, L b * divg src dst w b) = ∑ b ∈ T, D * m b * q b := by
      calc
        _ = ∑ b ∈ T, L b * divg src dst w b := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro b _ hb
          simp [L,hb]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro b hb
          simp [L,hb,cal b]
    rw [eq] at pos
    exact pos
  refine ⟨T,reach,total,?_⟩
  by_contra! dead
  exact (ne_of_gt total) (Finset.sum_eq_zero fun b hb => by rw [dead b hb,mul_zero])

variable {X : Scheme.{u}} (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]

/-- Use the actual bank masks with DOT's contact divergence. One set of
homogeneous forms works for all calibrated ledgers and all starting edges.
Calibration and absence of a return are separate geometric checks. -/
theorem exchange_on_bank {ι : Type*} (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (x : B → X) (hx : ∀ b, x b ∈ embeddedU X e a)
    (N : ℕ) (G : ι → MvPolynomial σ K) (hG : ∀ i,(G i).IsHomogeneous N)
    (hc : ∀ b, x b ∈ globalCut e G)
    (mask : Masks (cutIdeal e a ha N G hG) (fun b => chartPrime
      ((Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e) ⟨x b,hx b⟩)) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀,
      ∃ H : B → MvPolynomial σ K, (∀ b, (H b).IsHomogeneous D) ∧
        ∀ (s t : E → B) (weights : E → ℚ) (e₀ : E),
        (∀ l, 0 ≤ weights l) → 0 < weights e₀ →
        ∀ (den : ℚ) (mult read : B → ℚ),
        (∀ b, divg s t weights b = den * mult b * read b) →
        returnsTo s t weights (t e₀) (s e₀) ∨
        ∃ T : Finset B,
          (∀ b, b ∈ T ↔ returnsTo s t weights (t e₀) b) ∧
          closure {y : X | y ∈ globalCut e G ∧ y ∈ embeddedU X e a ∧
            (∑ b ∈ T, H b) ∉ (e y).asHomogeneousIdeal} =
            (⋃ b ∈ T, closure ({x b} : Set X)) ∧
          0 < ∑ b ∈ T, den * mult b * read b ∧ ∃ b ∈ T, read b ≠ 0 := by
  obtain ⟨d,make⟩ := homogeneous_masks e a ha x hx N G hG hc mask
  refine ⟨d,?_⟩
  intro D hD
  obtain ⟨H,hH,selectH⟩ := make D hD
  refine ⟨H,hH,?_⟩
  intro s t weights e₀ hw hpos den mult read cal
  rcases return_or_flux s t weights e₀ hw hpos den mult read cal with ret | ⟨T,r,h,moved⟩
  · exact Or.inl ret
  exact Or.inr ⟨T,r,selectH T,h,moved⟩

#print axioms return_or_flux
#print axioms exchange_on_bank
end Exchange


section Conic
open GSTNativeContactExchangePotential GSTNativeConicExchange GSTNativeSymmetricConic

/-- The conic application uses DOT's actual signed contact table.
The class comparison on the original scheme is a separate question. -/
def signedContact (a : Pattern) : ℚ := ∑ b : Pattern, contact a b * parity b

theorem conic_reach (a b : Pattern)
    (h : returnsTo (Prod.fst : Edge → Pattern) Prod.snd weight a b) :
    reaches a b := by
  unfold returnsTo at h
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ edge ih =>
    obtain ⟨⟨i,j⟩,rfl,rfl,hij⟩ := edge
    exact Relation.ReflTransGen.tail ih hij

theorem conic_calibration (b : Pattern) :
    divg (Prod.fst : Edge → Pattern) Prod.snd weight b =
      (3/4:ℚ) * 1 * signedContact b := by
  rw [mul_one]
  exact conic_divergence b

/-- A single family of masks for all positive edges. The signed value
is computed from the contact table, independently of the mask choice. -/
theorem conic_selector {X : Scheme.{u}} (e : X ⟶ Proj (grade (σ:=σ) (K:=K)))
    [IsClosedImmersion e] {ι : Type*} (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1)
    (x : Pattern → X) (hx : ∀ b, x b ∈ embeddedU X e a)
    (N : ℕ) (G : ι → MvPolynomial σ K) (hG : ∀ i,(G i).IsHomogeneous N)
    (hc : ∀ b, x b ∈ globalCut e G)
    (mask : Masks (cutIdeal e a ha N G hG) (fun b => chartPrime
      ((Proj.isAffineOpen_basicOpen _ _ ha zero_lt_one).preimage e) ⟨x b,hx b⟩)) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀,
      ∃ H : Pattern → MvPolynomial σ K, (∀ b, (H b).IsHomogeneous D) ∧
        ∀ l : Edge, 0 < weight l →
          signedContact l.2 = 8 ∧
          closure {y : X | y ∈ globalCut e G ∧ y ∈ embeddedU X e a ∧
            H l.2 ∉ (e y).asHomogeneousIdeal} = closure ({x l.2} : Set X) := by
  obtain ⟨d,h⟩ := exchange_on_bank (E:=Edge) e a ha x hx N G hG hc mask
  refine ⟨d,?_⟩
  intro D hD
  obtain ⟨H,hH,applyH⟩ := h D hD
  refine ⟨H,hH,?_⟩
  intro l hl
  rcases applyH Prod.fst Prod.snd weight l weight_nonnegative hl (3/4)
      (fun _ => 1) signedContact conic_calibration with back | ⟨T,reach,cut,_,_⟩
  · exact False.elim (positive_no_return l hl (conic_reach _ _ back))
  have odd := (positive_orient l hl).2
  have single : T = {l.2} := by
    ext b
    rw [Finset.mem_singleton,reach]
    constructor
    · intro hr
      exact no_return_from_odd l.2 b odd (conic_reach _ _ hr)
    · rintro rfl
      exact Relation.ReflTransGen.refl
  constructor
  · rw [signedContact,conic_signed_row,odd]
    norm_num
  · rw [single] at cut
    simpa using cut

#print axioms conic_reach
#print axioms conic_calibration
#print axioms conic_selector
end Conic

end GSTAstraProjection
