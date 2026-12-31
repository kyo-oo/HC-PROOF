import GSTNativeProperFamily
import GSTNativeActualFiniteProjection

/-! For any finite mixed-grade bank on the genuine original X, produce
one proper flag of homogeneous cuts. Incidences may obstruct length one;
this theorem promises actual support and grade only. -/
noncomputable section
namespace GSTNativeAllGradeFlag
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open GSTNativeLinearAxisChart GSTNativeHomogeneousCutGeneration
open GSTNativeProperCutStep GSTNativeActualMixedBranchBank GSTNativeGlobalProperCutAvoidance
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
universe u
variable {σ K : Type} [Field K] [Infinite K] [Finite σ]
variable {X : Scheme.{0}} [IsNoetherian X]
variable (e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))) [IsClosedImmersion e]

noncomputable def highBank (S : Finset X) (k : ℕ) : Finset X := by
  classical
  exact S.filter (fun x => (k : ℕ∞) ≤ Order.coheight x)

theorem grade_outside_bank (S : Finset X) (p : ℕ)
    (hS : ∀ x ∈ S, (p : ℕ∞) ≤ Order.coheight x)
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
  exact (not_le_of_gt hy) ((hS x hx).trans (Order.coheight_anti hle))

def rows (A : ℕ → MvPolynomial σ K) (r : ℕ) : Fin r → MvPolynomial σ K :=
  fun i => A (r-(i.val+1))

theorem nested_flag_rows (f : X ⟶ Spec (.of K)) [Smooth f]
    (S : Finset X) (n N : ℕ)
    (hav : ∀ k ≤ n+1, ∀ z : ProjectiveSpectrum (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K)),
      z ∉ closure ((fun x : X => e x) '' (highBank S k : Set X)) →
      ∃ H : MvPolynomial σ K, H.IsHomogeneous N ∧
        H ∈ (ProjectiveSpectrum.vanishingIdeal ((fun x : X => e x) '' (highBank S k : Set X))).toIdeal^2 ∧
        H ∉ z.asHomogeneousIdeal.toIdeal) :
    ∃ A : ℕ → MvPolynomial σ K,
      (∀ k<n+1, (A k).IsHomogeneous N) ∧
      (∀ p≤n+1, ∀ x∈globalCut e (rows A p), (p : ℕ∞) ≤ Order.coheight x) ∧
      (∀ k<n+1, ∀ x∈S, ((k+1 : ℕ) : ℕ∞) ≤ Order.coheight x → A k ∈ (e x).asHomogeneousIdeal) := by
  classical
  have main : ∀ r≤n+1, ∃ A : ℕ → MvPolynomial σ K,
      (∀ k<r, (A k).IsHomogeneous N) ∧
      (∀ p≤r, ∀ x∈globalCut e (rows A p), (p : ℕ∞) ≤ Order.coheight x) ∧
      (∀ k<r, ∀ x∈S, ((k+1 : ℕ) : ℕ∞) ≤ Order.coheight x → A k ∈ (e x).asHomogeneousIdeal) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨fun _ => 0, ?_, ?_, ?_⟩
      · intro k hk; omega
      · intro p hp x hx
        have : p=0 := by omega
        subst p; simp
      · intro k hk; omega
    | succ r ih =>
      intro hr
      obtain ⟨A,hA,hlo,hbank⟩ := ih (by omega)
      let G := rows A r
      have hG (i : Fin r) : (G i).IsHomogeneous N := by
        change (A (r-(i.val+1))).IsHomogeneous N
        exact hA _ (by omega)
      let B := mixedBank (supportIdeal e G)
      let t := (fun x : X => e x) '' (highBank S (r+1) : Set X)
      have hout (b : B) : e b.val ∉ closure t := by
        refine grade_outside_bank e (highBank S (r+1)) (r+1) ?_ b.val ?_
        · intro x hx
          unfold highBank at hx
          exact (Finset.mem_filter.mp hx).2
        · rw [cut_generic_grade e f N r G hG (hlo r le_rfl) b.val b.property]
          exact_mod_cast (Nat.lt_succ_self r)
      obtain ⟨H,hH,hm,hn⟩ := common_square_avoidance_at_degree t N (hav (r+1) hr) (fun b : B => e b.val) hout
      let A' := fun k => if k=r then H else A k
      have keep (p : ℕ) (hp : p ≤ r) : rows A' p = rows A p := by
        funext i
        have hne : p-(i.val+1) ≠ r := by omega
        simp [rows,A',hne]
      have hcons : rows A' (r+1) = Fin.cons H G := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [rows,A']
        · have he : r+1-(j.succ.val+1)=r-(j.val+1) := by simp
          have hne : r-(j.val+1) ≠ r := by omega
          simp [rows,A',G,he,hne]
      refine ⟨A', ?_, ?_, ?_⟩
      · intro k hk
        by_cases he:k=r
        · simpa [A',he] using hH
        · simpa [A',he] using hA k (by omega)
      · intro p hp
        by_cases he:p=r+1
        · subst p
          rw [hcons]
          exact strict_extension e f N r G hG (hlo r le_rfl) H (fun y hy => hn ⟨y,hy⟩)
        · rw [keep p (by omega)]
          exact hlo p (by omega)
      · intro k hk x hx hgrade
        by_cases he:k=r
        · subst k
          have hm' : H ∈ (ProjectiveSpectrum.vanishingIdeal t).toIdeal := (Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0)) hm
          have hx' : x ∈ highBank S (r+1) := by
            unfold highBank
            exact Finset.mem_filter.mpr ⟨hx,hgrade⟩
          have hHx : H ∈ (e x).asHomogeneousIdeal := (ProjectiveSpectrum.mem_vanishingIdeal t H).mp hm' _ ⟨x,hx',rfl⟩
          simpa [A'] using hHx
        · simpa [A',he] using hbank k (by omega) x hx hgrade
  exact main (n+1) le_rfl


/-- A point of the exact grade in a proper cut is an actual generic
branch, regardless of nonreduced scheme multiplicity. -/
theorem cut_eq_grade_point_generic (f : X ⟶ Spec (.of K)) [Smooth f]
    (N p : ℕ) (G : Fin p → MvPolynomial σ K) (hG : ∀ i,(G i).IsHomogeneous N)
    (hlo : ∀ x∈globalCut e G, (p : ℕ∞) ≤ Order.coheight x)
    (x : X) (hx : x∈globalCut e G) (hg : Order.coheight x=p) :
    x∈mixedBank (supportIdeal e G) := by
  have hxs : x∈((supportIdeal e G).support : Set X) := by
    rwa [supportIdeal_support]
  rw [actual_support_decomposes] at hxs
  simp only [Set.mem_iUnion] at hxs
  obtain ⟨y,hy,hxy⟩ := hxs
  have gy := cut_generic_grade e f N p G hG hlo y hy
  have hle : x ≤ y := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hxy)
  by_cases he:x=y
  · rwa [he]
  · have hlt : x < y := by
      rw [lt_iff_le_not_ge]
      refine ⟨hle,?_⟩
      intro hge
      exact he (inseparable_iff_eq.mp ((Scheme.le_iff_specializes.mp hge).antisymm ((Scheme.le_iff_specializes.mp hle))))
    have ht : Order.coheight y < ⊤ := by simp [gy]
    have hc := Order.coheight_strictAnti hlt ht
    rw [hg,gy] at hc
    exact False.elim (lt_irrefl _ hc)

/- One genuine finite morphism contains every marked atom across all
mixed grades as generic support of its nested inverse coordinate flag. -/
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem actual_all_grade_flag (f : X ⟶ Spec (.of K)) [Smooth f]
    (S : Finset X) (n : ℕ) (hbound : ∀ x : X, Order.coheight x≤n) :
    ∃ (N : ℕ) (A : ℕ → MvPolynomial σ K), 0<N ∧
      (∀ k<n+1,(A k).IsHomogeneous N) ∧
      (∀ p≤n, ∀ x∈S, Order.coheight x=p → x∈mixedBank (supportIdeal e (rows A p))) ∧
      ∃ π : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=Fin (n+1)) (K:=K)), IsFinite π ∧
        ∀ p : ℕ, ∀ hp : p≤n,
        (fun x : X => π x) ⁻¹' ProjectiveSpectrum.zeroLocus _
          (Set.range (fun i : Fin p => MvPolynomial.X (R:=K) (⟨n+1-p+i.val,by omega⟩ : Fin (n+1)))) =
          globalCut e (rows A p) := by
  classical
  choose b hb using (fun k : Fin (n+2) => square_degree_avoidance ((fun x : X => e x) '' (highBank S k.val : Set X)))
  let N := max 1 (Finset.univ.sup b)
  have hNp : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hav (k : ℕ) (hk : k≤n+1) := hb (⟨k,by omega⟩ : Fin (n+2)) N
    ((Finset.le_sup (f:=b) (Finset.mem_univ (⟨k,by omega⟩ : Fin (n+2)))).trans (le_max_right _ _))
  obtain ⟨A,hA,hlo,hbank⟩ := nested_flag_rows e f S n N hav
  have hG (p : ℕ) (hp : p≤n+1) (i : Fin p) : (rows A p i).IsHomogeneous N := by
    exact hA _ (by change p-(i.val+1)<n+1; omega)
  have hxcut (p : ℕ) (hp : p≤n) (x : X) (hx : x∈S) (hgrade : Order.coheight x=p) :
      x∈globalCut e (rows A p) := by
    apply (cut_member e _ x).mpr
    intro i
    apply hbank _ (by change p-(i.val+1)<n+1; omega) x hx
    rw [hgrade]
    exact_mod_cast (show p-(i.val+1)+1≤p by omega)
  have hEmpty : globalCut e (rows A (n+1)) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have he := (hlo (n+1) le_rfl x hx).trans (hbound x)
    have hn : ¬ ((n+1 : ℕ) : ℕ∞) ≤ n := by exact_mod_cast (show ¬ n+1 ≤ n by omega)
    exact hn (by simpa only [ENat.coe_add,ENat.coe_one] using he)
  obtain ⟨π,hfin,hpre⟩ := GSTNativeActualFiniteProjection.finite_from_empty_bank (σ:=σ) (τ:=Fin (n+1)) (K:=K) e N (rows A (n+1)) (hG _ le_rfl) hNp hEmpty
  refine ⟨N,A,hNp,hA,?_,π,hfin,?_⟩
  · intro p hp x hx hgrade
    exact cut_eq_grade_point_generic e f N p (rows A p) (hG p (by omega)) (hlo p (by omega)) x (hxcut p hp x hx hgrade) hgrade
  · intro p hp
    let j : Fin p → Fin (n+1) := fun i => ⟨n+1-p+i.val,by omega⟩
    have hh := hpre j
    have hr : (fun i => rows A (n+1) (j i)) = rows A p := by
      funext i
      change A (n+1-((n+1-p+i.val)+1))=A (p-(i.val+1))
      congr 1 <;> omega
    rw [hr] at hh
    exact hh

#print axioms cut_eq_grade_point_generic
#print axioms actual_all_grade_flag
#print axioms grade_outside_bank
#print axioms nested_flag_rows
end GSTNativeAllGradeFlag
