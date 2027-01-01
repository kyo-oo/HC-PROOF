import GSTNativeBasepointFreeExtension
import GSTNativeActualFiniteProjection

/-! Actual finite projection of any Noetherian closed projective
scheme with finite coheight bound. Strict geometric cut growth does
not require smoothness or reducedness, and retains all existing rows. -/
noncomputable section
namespace GSTNativeSingularFiniteProjection
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open GSTNativeLinearAxisChart GSTNativeActualPrimeBank GSTNativeEmbeddedLinearAxisPencil
open GSTNativeHomogeneousCutGeneration GSTNativeProperCutStep GSTNativeActualMixedBranchBank
open GSTNativeActualFiniteProjection
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
universe u
variable {σ K : Type u} [Field K] [Infinite K] [Finite σ]
variable {X : Scheme.{u}} [IsNoetherian X]
variable (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
theorem strict_extension_bounded (n r : ℕ) (hbound : ∀ x : X, Order.coheight x ≤ n) (F : Fin r → MvPolynomial σ K)
    (hlow : ∀ x ∈ globalCut e F, (r : ℕ∞) ≤ Order.coheight x)
    (H : MvPolynomial σ K)
    (havoid : ∀ y ∈ mixedBank (supportIdeal e F), H ∉ (e y).asHomogeneousIdeal) :
    ∀ x ∈ globalCut e (Fin.cons H F), (r+1 : ℕ∞) ≤ Order.coheight x := by
  intro x hx
  have hh := (cut_member e _ x).mp hx
  have hxF : x ∈ globalCut e F := (cut_member e _ _).mpr (fun i => by simpa using hh i.succ)
  have hxI : x ∈ ((supportIdeal e F).support : Set X) := by
    rwa [supportIdeal_support]
  rw [actual_support_decomposes] at hxI
  simp only [Set.mem_iUnion] at hxI
  obtain ⟨y,hy,hxy⟩ := hxI
  have hycut : y ∈ globalCut e F := by
    obtain ⟨z,_,rfl⟩ := (mem_mixedBank _ y).mp hy
    rw [←supportIdeal_support]
    exact z.property
  have hle : x ≤ y := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hxy)
  have hlt : x < y := by
    rw [lt_iff_le_not_ge]
    refine ⟨hle,?_⟩
    intro hge
    have he : x = y := inseparable_iff_eq.mp ((Scheme.le_iff_specializes.mp hge).antisymm (Scheme.le_iff_specializes.mp hle))
    exact havoid y hy (by simpa [he] using hh 0)
  have hfin : Order.coheight y < ⊤ := lt_of_le_of_lt (hbound y) (by simp)
  have he : Order.coheight y + 1 ≤ Order.coheight x := (ENat.add_one_le_iff (ne_of_lt hfin)).2 (Order.coheight_strictAnti hlt hfin)
  have hh : (r:ℕ∞)+1 ≤ Order.coheight y+1 := by
    simpa only [add_comm] using add_le_add_right (hlow y hycut) 1
  exact hh.trans he
theorem extend_rows_bounded (n : ℕ) (hbound : ∀ x : X, Order.coheight x ≤ n)
    (N r : ℕ) (F : Fin r → MvPolynomial σ K)
    (hF : ∀ i,(F i).IsHomogeneous N)
    (hlow : ∀ x∈globalCut e F, (r : ℕ∞) ≤ Order.coheight x) (k : ℕ) :
    ∃ G : Fin (r+k) → MvPolynomial σ K,
      (∀ i,(G i).IsHomogeneous N) ∧
      (∀ x∈globalCut e G, ((r+k : ℕ) : ℕ∞) ≤ Order.coheight x) ∧
      ∃ j : Fin r → Fin (r+k), Function.Injective j ∧ ∀ i,G (j i)=F i := by
  induction k with
  | zero =>
    exact ⟨F,hF,hlow,id,Function.injective_id,fun i => rfl⟩
  | succ k ih =>
    obtain ⟨G,hG,hlo,j,hj,he⟩ := ih
    let B := mixedBank (supportIdeal e G)
    obtain ⟨a,ha,havoid⟩ := actual_bank_common_axis X e (fun b : B => b.val)
    let H := a^N
    have hH : H.IsHomogeneous N := by
      unfold H
      simpa using ha.pow N
    have hn : ∀ y∈B,H ∉ (e y).asHomogeneousIdeal := by
      intro y hy
      have hb := havoid ⟨y,hy⟩
      change a ∉ (e y).asHomogeneousIdeal at hb
      intro h
      let P := (e y).asHomogeneousIdeal.toIdeal
      have hp : P.IsPrime := (e y).isPrime
      exact hb (Ideal.IsPrime.mem_of_pow_mem hp N h)
    refine ⟨Fin.cons H G,?_,?_,(fun i => (j i).succ),?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun t => ?_) i
      · simpa using hH
      · simpa using hG t
    · have h := strict_extension_bounded e n (r+k) hbound G hlo H hn
      intro x hx
      change (((r+k)+1:ℕ):ℕ∞) ≤ Order.coheight x
      rw [ENat.natCast_add,ENat.natCast_one]
      exact h x hx
    · intro i i' hii
      exact hj (Fin.succ_injective _ hii)
    · intro i
      simpa using he i

theorem actual_basepoint_free_extension_bounded
    (N r n : ℕ) (hr : r ≤ n+1) (F : Fin r → MvPolynomial σ K)
    (hF : ∀ i,(F i).IsHomogeneous N)
    (hlow : ∀ x∈globalCut e F, (r : ℕ∞) ≤ Order.coheight x)
    (hbound : ∀ x : X, Order.coheight x ≤ n) :
    ∃ G : Fin (n+1) → MvPolynomial σ K,
      (∀ i,(G i).IsHomogeneous N) ∧
      globalCut e G = ∅ ∧
      ∃ j : Fin r → Fin (n+1), Function.Injective j ∧ ∀ i,G (j i)=F i := by
  have h : r+(n+1-r)=n+1 := by omega
  have h' := extend_rows_bounded e n hbound N r F hF hlow (n+1-r)
  rw [h] at h'
  obtain ⟨G,hG,hlo,j,hj,he⟩ := h'
  refine ⟨G,hG,?_,j,hj,he⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hh := (hlo x hx).trans (hbound x)
  exact (not_le_of_gt (by exact_mod_cast Nat.lt_succ_self n : (n:ℕ∞) < ((n+1:ℕ):ℕ∞))) hh


include e in
theorem actual_singular_finite_projection
    (n : ℕ) (hbound : ∀ x : X, Order.coheight x ≤ n) :
    ∃ f : X ⟶ Proj (grade (σ:=ULift.{u} (Fin (n+1))) (K:=K)), IsFinite f := by
  let F : Fin 0 → MvPolynomial σ K := fun i => Fin.elim0 i
  have hF : ∀ i,(F i).IsHomogeneous 1 := fun i => Fin.elim0 i
  have hlow : ∀ x ∈ globalCut e F, (0 : ℕ∞) ≤ Order.coheight x := by
    intro x hx
    simp
  obtain ⟨G,hG,hEmpty,_,_,_⟩ := actual_basepoint_free_extension_bounded e 1 0 n (by omega) F hF hlow hbound
  let H : ULift.{u} (Fin (n+1)) → MvPolynomial σ K := fun j=>G j.down
  have hH : ∀ j,(H j).IsHomogeneous 1 := fun j=>hG j.down
  have hrange : Set.range H=Set.range G := by
    ext q
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j.down,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨ULift.up j,rfl⟩
  have hEmpty' : globalCut e H=∅ := by
    unfold globalCut at *
    rwa [hrange]
  obtain ⟨f,hf,_⟩ := finite_from_empty_bank (τ:=ULift.{u} (Fin (n+1))) e 1 H hH (by omega) (show globalCut e H = ∅ from hEmpty')
  exact ⟨f,hf⟩

#print axioms strict_extension_bounded
#print axioms actual_singular_finite_projection
end GSTNativeSingularFiniteProjection
