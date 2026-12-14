import GSTOwnerExoticMixedReceipt
import GSTOwnerExoticTraceArc

/-! # Exact first nonvanishing jet rank, in the owner's mixed receipt
A nonconstant scalar arc may have arbitrary positive first order d.
The sampled leading jet coefficients of its powers give an invertible
receipt table at EVERY finite depth. This proves the scalar rank law;
geometric native compatibility must be proved on actual chart maps.
-/
noncomputable section
open scoped BigOperators
namespace GSTOwnerExoticJetTrace
open GSTOwnerExoticMixedReceipt Polynomial

def jetMatrix (g : Polynomial ℚ) (d n : ℕ) : Fin n → Fin n → ℚ :=
  fun i j => (((Polynomial.X ^ d)*g) ^ (j : ℕ)).coeff (d*i.val)

theorem jet_matrix_zero_above (g : Polynomial ℚ) (d n : ℕ) (hd : 0 < d)
    (i j : Fin n) (hij : i < j) : jetMatrix g d n i j = 0 := by
  unfold jetMatrix
  rw [mul_pow,← pow_mul,Polynomial.coeff_X_pow_mul']
  have hlt : d*i.val < d*j.val := Nat.mul_lt_mul_of_pos_left hij hd
  simp [not_le_of_gt hlt]

theorem jet_matrix_diagonal (g : Polynomial ℚ) (d n : ℕ) (i : Fin n) :
    jetMatrix g d n i i = (g.coeff 0) ^ (i : ℕ) := by
  unfold jetMatrix
  rw [mul_pow,← pow_mul,Polynomial.coeff_X_pow_mul']
  simp [Polynomial.coeff_zero_eq_eval_zero]

/-- The leading jet table needs no assumption that the arc has a
nonzero FIRST derivative. The actual first nonzero order is sufficient.
A triangular argument proves independence of all finite power windows. -/
theorem triangular_receipt_injective {n : ℕ} (M : Fin n → Fin n → ℚ)
    (hzero : ∀ i j, i < j → M i j=0)
    (hdiag : ∀ i, M i i ≠ 0) :
    Function.Injective (receipt M) := by
  intro a b hab
  let c := a-b
  have hrc : receipt M c=0 := by
    change receipt M (a-b)=0
    rw [map_sub,hab,sub_self]
  have hc : ∀ i : Fin n, c i=0 := by
    intro i
    induction i using Fin.strong_induction_on with
    | h i ih =>
      have hs : (∑ j : Fin n, M i j*c j)=0 := congrArg (fun f : Fin n → ℚ => f i) hrc
      rw [Finset.sum_eq_single i] at hs
      · exact (mul_eq_zero.mp hs).resolve_left (hdiag i)
      · intro j _ hji
        by_cases hj : j < i
        · rw [ih j hj,mul_zero]
        · have hij : i < j := lt_of_le_of_ne (le_of_not_gt hj) (Ne.symm hji)
          rw [hzero i j hij,zero_mul]
      · simp
  have h : c=0 := funext hc
  exact sub_eq_zero.mp h

theorem jet_receipt_rank_exact (g : Polynomial ℚ) (d n : ℕ)
    (hd : 0 < d) (hg : g.coeff 0 ≠ 0) :
    Module.finrank ℚ (LinearMap.range (receipt (jetMatrix g d n))) = n := by
  have hi := triangular_receipt_injective (jetMatrix g d n)
    (jet_matrix_zero_above g d n hd)
    (fun i => by rw [jet_matrix_diagonal]; exact pow_ne_zero _ hg)
  have hir : Function.Injective (receipt (jetMatrix g d n)).rangeRestrict := by
    intro a b h
    exact hi (congrArg Subtype.val h)
  have hlo := LinearMap.finrank_le_finrank_of_injective hir
  have hup := (LinearMap.range (receipt (jetMatrix g d n))).finrank_le
  rw [Module.finrank_pi] at hlo hup
  simp only [Fintype.card_fin] at hlo hup
  exact le_antisymm hup hlo

section NativeJetCompiler

variable {X Y A A0 : Type*}
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  [AddCommGroup A] [Module ℚ A] [AddCommGroup A0] [Module ℚ A0]

/-- Mix genuine native readback letters using the jet coefficients
themselves. This is a rational algebraic correspondence sum, so the
scalar trace jet is not merely a formal observable unrelated to the
actual native class map. -/
def mixRead {n : ℕ} (g : Polynomial ℚ) (d : ℕ)
    (R : Fin n → A →ₗ[ℚ] A0) (j : Fin n) : A →ₗ[ℚ] A0 :=
  ∑ i, jetMatrix g d n j i • R i

theorem native_jet_commutes {n : ℕ} (g : Polynomial ℚ) (d : ℕ)
    (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] X)
    (R : Fin n → A →ₗ[ℚ] A0) (r : Fin n → Y →ₗ[ℚ] X)
    (hnat : ∀ i a, cl0 (R i a) = r i (cl a)) (j : Fin n) (a : A) :
    cl0 (mixRead g d R j a) = mixRead g d r j (cl a) := by
  simp [mixRead,LinearMap.sum_apply,map_sum,map_smul,hnat]

/-- Exact Kronecker return tags on a genuine auxiliary product can
be recompiled into a FULL-RANK trace-jet readback without presupposing
an algebraic source of the original Hodge input. -/
theorem mixed_jet_return_of_delta {n : ℕ} (g : Polynomial ℚ) (d : ℕ)
    (e : Fin n → X →ₗ[ℚ] Y) (r : Fin n → Y →ₗ[ℚ] X)
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0)
    (j i : Fin n) (x : X) :
    mixRead g d r j (e i x) = jetMatrix g d n j i • x := by
  simp only [mixRead,LinearMap.sum_apply,LinearMap.smul_apply,hδ]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- The full native trace-arc to source-birth chain. The receipt
is compiled and its rank is proved, rather than supplied as a gate.
Only genuine split tags and the geometric repair equation are inputs. -/
theorem native_source_of_compiled_trace_jet
    {n : ℕ} {K : Type*} [AddCommGroup K] [Module ℚ K] [FiniteDimensional ℚ K]
    (g : Polynomial ℚ) (d : ℕ) (hd : 0 < d) (hg : g.coeff 0 ≠ 0)
    (cl : A →ₗ[ℚ] Y) (cl0 : A0 →ₗ[ℚ] X)
    (F G : Y →ₗ[ℚ] A) (e : Fin n → X →ₗ[ℚ] Y) (r : Fin n → Y →ₗ[ℚ] X)
    (R : Fin n → A →ₗ[ℚ] A0)
    (hnat : ∀ i a, cl0 (R i a) = r i (cl a))
    (hδ : ∀ i j x, r i (e j x) = if i=j then x else 0)
    (E : Y →ₗ[ℚ] Y) (B : K →ₗ[ℚ] Y) (C : Y →ₗ[ℚ] K)
    (hglue : ∀ y, y - E y = cl (F y) + B (C y))
    (depth : ℕ) (htail : ∀ y, cl (G y) = (E ^ depth) y)
    (hw : Module.finrank ℚ K < n) (x : X) :
    ∃ (c : Fin n → ℚ) (j : Fin n) (z : Y),
      receipt (jetMatrix g d n) c j ≠ 0 ∧ C z=0 ∧
      cl0 ((receipt (jetMatrix g d n) c j)⁻¹ • mixRead g d R j
        (F z + G (GSTOwnerDefectAmplification.targetWave e x c))) = x := by
  have hrank : Module.finrank ℚ K <
      Module.finrank ℚ (LinearMap.range (receipt (jetMatrix g d n))) := by
    rw [jet_receipt_rank_exact g d n hd hg]
    exact hw
  obtain ⟨c,j,z,hcj,hcz,_,hx⟩ := native_source_of_mixed_eventual_jet
    cl cl0 F G (jetMatrix g d n) e (mixRead g d r) (mixRead g d R)
    (native_jet_commutes g d cl cl0 R r hnat) (mixed_jet_return_of_delta g d e r hδ)
    E B C hglue depth htail hrank x
  exact ⟨c,j,z,hcj,hcz,hx⟩

end NativeJetCompiler

#print axioms jet_receipt_rank_exact
#print axioms native_jet_commutes
#print axioms mixed_jet_return_of_delta
#print axioms native_source_of_compiled_trace_jet
end GSTOwnerExoticJetTrace
