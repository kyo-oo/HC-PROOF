import GSTNativeJacobianPulse
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Native critical-value mask. The identities are equalities of actual
Jacobian ideals, not just radical/support or formal coefficient identities.
The common derivative rows and a Bezout identity are explicit receipts. -/
open scoped BigOperators
namespace GSTNativeJacobianPulse
variable {R I : Type*} [CommRing R]

theorem squarefree_critical_mask (f d a b : R) (g : I → R)
    (hb : a*f+b*d=1) :
    jacIdeal f (fun i => d*g i) = jacIdeal f g := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    rcases hz with hz | ⟨i,rfl⟩
    · have e : z=f := by simpa using hz
      subst z
      exact value_mem f g
    · exact (jacIdeal f g).mul_mem_left d (row_mem f g i)
  · apply Ideal.span_le.mpr
    intro z hz
    rcases hz with hz | ⟨i,rfl⟩
    · have e : z=f := by simpa using hz
      subst z
      exact value_mem f _
    · let J := jacIdeal f (fun j => d*g j)
      have h1 : (a*g i)*f∈J := J.mul_mem_left _ (value_mem f _)
      have h2 : b*(d*g i)∈J := J.mul_mem_left _ (row_mem f _ i)
      have e : (a*g i)*f+b*(d*g i)=g i := by
        calc
          _ = (a*f+b*d)*g i := by ring
          _ = _ := by rw [hb,one_mul]
      exact e ▸ J.add_mem h1 h2

theorem critical_pair_mask (f h : R) (g : I → R)
    (hc : IsCoprime f h) :
    jacIdeal (f*h) g = jacIdeal f g ⊓ jacIdeal h g := by
  let A : Ideal R := Ideal.span {f}
  let B : Ideal R := Ideal.span {h}
  let J : Ideal R := Ideal.span (Set.range g)
  have hc' : A ⊔ B = ⊤ := (Ideal.isCoprime_span_singleton_iff f h).mpr hc |>.sup_eq
  have hcJ : (A ⊔ J) ⊔ (B ⊔ J) = ⊤ := by
    apply top_unique
    rw [← hc']
    exact sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right)
  simp only [jacIdeal, Ideal.span_union, ← Ideal.span_singleton_mul_span_singleton]
  change A * B ⊔ J = (A ⊔ J) ⊓ (B ⊔ J)
  rw [← Ideal.mul_eq_inf_of_coprime hcJ]
  apply le_antisymm
  · apply sup_le
    · exact mul_le_mul' le_sup_left le_sup_left
    · have hh : J * (A ⊔ B) ≤ (A ⊔ J)*(B ⊔ J) := by
        rw [Ideal.mul_sup]
        apply sup_le
        · rw [mul_comm J A]
          exact mul_le_mul' le_sup_left le_sup_right
        · exact mul_le_mul' le_sup_right le_sup_left
      simpa [hc'] using hh
  · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    exact sup_le (sup_le le_sup_left (Ideal.mul_le_left.trans le_sup_right))
      (sup_le (Ideal.mul_le_right.trans le_sup_right) (Ideal.mul_le_left.trans le_sup_right))

theorem critical_finite_mask {L : Type*} (s : Finset L) (f : L → R) (g : I → R)
    (hc : (s : Set L).Pairwise fun i j => IsCoprime (f i) (f j)) :
    jacIdeal (∏ i ∈ s, f i) g = ⨅ i ∈ s, jacIdeal (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      have htop : jacIdeal (1 : R) g = ⊤ := (Ideal.eq_top_iff_one _).mpr (value_mem 1 g)
      rw [htop]
      simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.iInf_insert]
      have hcprod : IsCoprime (f i) (∏ j ∈ s, f j) := by
        clear ih
        have hh : ∀ j ∈ s, IsCoprime (f i) (f j) := by
          intro j hj
          exact hc (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
            (fun e => hi (e ▸ hj))
        clear hc hi
        induction s using Finset.induction_on with
        | empty =>
            rw [Finset.prod_empty]
            exact ⟨0,1,by simp⟩
        | @insert j s hj ih =>
            rw [Finset.prod_insert hj, IsCoprime.mul_right_iff]
            exact ⟨hh j (Finset.mem_insert_self j s),
              ih (fun k hk => hh k (Finset.mem_insert_of_mem hk))⟩
      rw [critical_pair_mask _ _ g hcprod, ih]
      intro j hj k hk hne
      exact hc (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) hne

/-- Distinct critical values over a field yield coprime level factors on
every actual chart carrying the field. -/
theorem critical_levels_coprime (f c e : R) (u : R)
    (hu : (c-e)*u=1) : IsCoprime (f-c) (f-e) := by
  refine ⟨-u, u, ?_⟩
  calc
    (-u)*(f-c)+u*(f-e)=(c-e)*u := by ring
    _=1 := hu

/-- For the actual chain-rule derivative rows of a square-free product,
the ideal is exactly the intersection of selected level ideals. -/
theorem critical_value_mask {K : Type*} [Field K] [Algebra K R]
    (s : Finset K) (f d a b : R) (g : I → R)
    (hBezout : a*(∏ c ∈ s, (f-algebraMap K R c)) + b*d = 1) :
    jacIdeal (∏ c ∈ s, (f-algebraMap K R c)) (fun i => d*g i) =
      ⨅ c ∈ s, jacIdeal (f-algebraMap K R c) g := by
  rw [squarefree_critical_mask _ d a b g hBezout]
  apply critical_finite_mask
  intro c hc e he hne
  apply critical_levels_coprime _ _ _ (algebraMap K R (c-e)⁻¹)
  rw [← map_sub, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne), map_one]

/-- The chain multiplier for a product with distinct roots is the sum
of products with one factor omitted. -/
def criticalMultiplier {L : Type*} [DecidableEq L] (s : Finset L) (f : L → R) : R :=
  ∑ c ∈ s, ∏ e ∈ s.erase c, f e

/-- Pairwise coprime factors produce their own Bezout receipt with the
product-rule chain multiplier. No derivative inverse is assumed. -/
theorem coprime_criticalMultiplier {L : Type*} [DecidableEq L]
    (s : Finset L) (f : L → R)
    (hc : (s : Set L).Pairwise fun i j => IsCoprime (f i) (f j)) :
    IsCoprime (∏ i ∈ s, f i) (criticalMultiplier s f) := by
  apply IsCoprime.prod_left
  intro j hj
  have hcprod : IsCoprime (f j) (∏ i ∈ s.erase j, f i) :=
    IsCoprime.prod_right fun i hi =>
      hc hj (Finset.mem_of_mem_erase hi) (Ne.symm (Finset.ne_of_mem_erase hi))
  have hd : f j ∣ ∑ c ∈ s.erase j, ∏ e ∈ s.erase c, f e := by
    apply Finset.dvd_sum
    intro c hc'
    exact Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr
      ⟨Ne.symm (Finset.ne_of_mem_erase hc'), hj⟩)
  obtain ⟨z,hz⟩ := hd
  obtain ⟨a,b,hab⟩ := hcprod
  have hr : criticalMultiplier s f =
      f j * z + ∏ e ∈ s.erase j, f e := by
    unfold criticalMultiplier
    rw [← Finset.sum_erase_add _ _ hj, hz]
  refine ⟨a-b*z,b,?_⟩
  rw [hr]
  calc
    _ = a * f j + b * (∏ e ∈ s.erase j, f e) := by ring
    _ = 1 := hab

/-- Fully explicit native chain-rule mask, with automatically paid
square-free Bezout and exact multiplicity preservation on each level. -/
theorem critical_value_mask_auto {K : Type*} [Field K] [Algebra K R]
    [DecidableEq K] (s : Finset K) (f : R) (g : I → R) :
    jacIdeal (∏ c ∈ s, (f-algebraMap K R c))
      (fun i => criticalMultiplier s (fun c => f-algebraMap K R c) * g i) =
      ⨅ c ∈ s, jacIdeal (f-algebraMap K R c) g := by
  have hc : (s : Set K).Pairwise
      (fun c e => IsCoprime (f-algebraMap K R c) (f-algebraMap K R e)) := by
    intro c hc e he hne
    apply critical_levels_coprime _ _ _ (algebraMap K R (c-e)⁻¹)
    rw [← map_sub, ← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne), map_one]
  obtain ⟨a,b,h⟩ := coprime_criticalMultiplier s _ hc
  exact critical_value_mask s f _ a b g h

end GSTNativeJacobianPulse

#print axioms GSTNativeJacobianPulse.squarefree_critical_mask
#print axioms GSTNativeJacobianPulse.critical_pair_mask
#print axioms GSTNativeJacobianPulse.critical_finite_mask
#print axioms GSTNativeJacobianPulse.critical_value_mask

#print axioms GSTNativeJacobianPulse.coprime_criticalMultiplier
#print axioms GSTNativeJacobianPulse.critical_value_mask_auto
