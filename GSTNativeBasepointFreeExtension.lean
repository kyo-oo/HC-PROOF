import GSTNativeProperCutStep

/-! Continue a genuine proper family on original X with homogeneous rows
of the SAME degree, retaining every earlier equation at an injective
position. Once the coheight bound is exceeded, the family is globally
basepoint free. This is the equation-level prerequisite for a finite
projective projection. -/
noncomputable section
namespace GSTNativeBasepointFreeExtension
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativeLinearAxisChart GSTNativeActualPrimeBank GSTNativeEmbeddedLinearAxisPencil
open GSTNativeHomogeneousCutGeneration GSTNativeProperCutStep
open GSTNativeActualMixedBranchBank
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
universe u
variable {σ K : Type u} [Field K] [Infinite K] [Finite σ]
variable {X : Scheme.{u}} [IsNoetherian X]
variable (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]

theorem extend_rows (f : X ⟶ Spec (.of K)) [Smooth f]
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
    · have h := strict_extension e f N (r+k) G hG hlo H hn
      intro x hx
      change (((r+k)+1:ℕ):ℕ∞) ≤ Order.coheight x
      rw [ENat.natCast_add,ENat.natCast_one]
      exact h x hx
    · intro i i' hii
      exact hj (Fin.succ_injective _ hii)
    · intro i
      simpa using he i

theorem actual_basepoint_free_extension (f : X ⟶ Spec (.of K)) [Smooth f]
    (N r n : ℕ) (hr : r ≤ n+1) (F : Fin r → MvPolynomial σ K)
    (hF : ∀ i,(F i).IsHomogeneous N)
    (hlow : ∀ x∈globalCut e F, (r : ℕ∞) ≤ Order.coheight x)
    (hbound : ∀ x : X, Order.coheight x ≤ n) :
    ∃ G : Fin (n+1) → MvPolynomial σ K,
      (∀ i,(G i).IsHomogeneous N) ∧
      globalCut e G = ∅ ∧
      ∃ j : Fin r → Fin (n+1), Function.Injective j ∧ ∀ i,G (j i)=F i := by
  have h : r+(n+1-r)=n+1 := by omega
  have h' := extend_rows e f N r F hF hlow (n+1-r)
  rw [h] at h'
  obtain ⟨G,hG,hlo,j,hj,he⟩ := h'
  refine ⟨G,hG,?_,j,hj,he⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hh := (hlo x hx).trans (hbound x)
  exact (not_le_of_gt (by exact_mod_cast Nat.lt_succ_self n : (n:ℕ∞) < ((n+1:ℕ):ℕ∞))) hh

#print axioms extend_rows
#print axioms actual_basepoint_free_extension
end GSTNativeBasepointFreeExtension
