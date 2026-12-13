import GSTOwnerDefectAmplification

/-! # Graded cardinal D-fold: independent residual return at different weights
The same auxiliary chart can carry residual directions from unrelated
original weights, with no identification between their cohomology modules.
-/
noncomputable section
open scoped BigOperators
namespace GSTOwnerGradedDefectAmplification

variable {I Y : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Y] [Module ℚ Y]
  {X : I → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℚ (X i)]

variable (U : ∀ i, Submodule ℚ (X i)) (W : Submodule ℚ Y)
    (e : ∀ i, X i →ₗ[ℚ] Y) (r : ∀ i, Y →ₗ[ℚ] X i)
    (he : ∀ i, U i ≤ W.comap (e i)) (hr : ∀ i, W ≤ (U i).comap (r i))

/-- Each tagged residual letter lives in its own weight. -/
def deposit : (∀ i, X i ⧸ U i) →ₗ[ℚ] Y ⧸ W where
  toFun x := ∑ i, ((U i).mapQ W (e i) (he i)) (x i)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum]

variable (hdiag : ∀ i x, r i (e i x) = x)
    (hoff : ∀ i j, i ≠ j → ∀ x, r i (e j x) = 0)

include hdiag hoff in
theorem read_deposit (x : ∀ i, X i ⧸ U i) (i : I) :
    (W.mapQ (U i) (r i) (hr i)) (deposit U W e he x) = x i := by
  classical
  have hd (a : X i ⧸ U i) :
      (W.mapQ (U i) (r i) (hr i)) (((U i).mapQ W (e i) (he i)) a) = a := by
    obtain ⟨b,rfl⟩ := (U i).mkQ_surjective a
    change (U i).mkQ (r i (e i b)) = (U i).mkQ b
    rw [hdiag]
  have ho (j : I) (hj : j ≠ i) (a : X j ⧸ U j) :
      (W.mapQ (U i) (r i) (hr i)) (((U j).mapQ W (e j) (he j)) a) = 0 := by
    obtain ⟨b,rfl⟩ := (U j).mkQ_surjective a
    change (U i).mkQ (r i (e j b)) = 0
    rw [hoff i j hj.symm]
    simp
  simp only [deposit, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  rw [Finset.sum_eq_single i]
  · exact hd _
  · intro j _ hj; exact ho j hj _
  · simp

include r hr hdiag hoff in
theorem deposit_injective : Function.Injective (deposit U W e he) := by
  intro x y h
  funext i
  have heq := congrArg (W.mapQ (U i) (r i) (hr i)) h
  simpa only [read_deposit U W e r he hr hdiag hoff] using heq

include e r he hr hdiag hoff in
theorem graded_defect_lower_bound
    [∀ i, FiniteDimensional ℚ (X i)] [FiniteDimensional ℚ Y] :
    (∑ i, Module.finrank ℚ (X i ⧸ U i)) ≤ Module.finrank ℚ (Y ⧸ W) := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (deposit_injective U W e r he hr hdiag hoff)
  simpa [Module.finrank_pi_fintype] using h

theorem deposit_surjective (hcomplete : ∀ y, (∑ i, e i (r i y)) = y) :
    Function.Surjective (deposit U W e he) := by
  intro y
  obtain ⟨a,rfl⟩ := W.mkQ_surjective y
  refine ⟨fun i => (U i).mkQ (r i a), ?_⟩
  change (∑ i, W.mkQ (e i (r i a))) = W.mkQ a
  rw [← map_sum, hcomplete]

include he hr hdiag hoff in
/-- Exact convolution law at one auxiliary chart, including unequal
original weight spaces. -/
theorem graded_defect_exact
    [∀ i, FiniteDimensional ℚ (X i)] [FiniteDimensional ℚ Y]
    (hcomplete : ∀ y, (∑ i, e i (r i y)) = y) :
    Module.finrank ℚ (Y ⧸ W) = ∑ i, Module.finrank ℚ (X i ⧸ U i) := by
  let E := LinearEquiv.ofBijective (deposit U W e he)
    ⟨deposit_injective U W e r he hr hdiag hoff,
      deposit_surjective U W e r he hcomplete⟩
  simpa [Module.finrank_pi_fintype] using E.finrank_eq.symm

section BalancedPadding

private theorem choose_increasing_to_half (N r k : ℕ) (h : r+k ≤ N/2) :
    N.choose r ≤ N.choose (r+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- Every original weight has at least the same central multiplicity
after n+2r projective slots are created. -/
theorem balanced_padding_binomial (n r p : ℕ) (hp : p≤n) :
    (n+2*r).choose r ≤ (n+2*r).choose (n+r-p) := by
  let N := n+2*r
  let j := n+r-p
  have hj : r ≤ j ∧ j ≤ N-r := by dsimp [j,N]; omega
  change N.choose r ≤ N.choose j
  by_cases h : j ≤ N/2
  · have ht := choose_increasing_to_half N r (j-r) (by omega)
    simpa [Nat.add_sub_cancel' hj.1] using ht
  · have ht := choose_increasing_to_half N r (N-j-r) (by omega)
    have he : r+(N-j-r)=N-j := by omega
    rw [he, Nat.choose_symm (by omega : j≤N)] at ht
    exact ht

/-- One strict middle-chart deficit bound forces ALL original weights
at once. No chosen primitive class or fixed original codimension is
part of this criterion. -/
theorem all_weights_of_balanced_defect (n r : ℕ) (D : Fin (n+1) → ℕ)
    (hsmall : (∑ p : Fin (n+1), (n+2*r).choose (n+r-p.val)*D p) <
      (n+2*r).choose r) :
    ∀ p, D p = 0 := by
  intro p
  by_contra hn
  have hd : 1≤D p := Nat.one_le_iff_ne_zero.mpr hn
  have hm := balanced_padding_binomial n r p.val (by omega)
  have hterm :
      (n+2*r).choose (n+r-p.val)*D p ≤
        ∑ i : Fin (n+1), (n+2*r).choose (n+r-i.val)*D i :=
    Finset.single_le_sum (f := fun i : Fin (n+1) => (n+2*r).choose (n+r-i.val)*D i) (fun i _ => Nat.zero_le _) (Finset.mem_univ p)
  have hbound : (n+2*r).choose r ≤
      (n+2*r).choose (n+r-p.val)*D p := by
    calc
      _ ≤ (n+2*r).choose (n+r-p.val) := hm
      _ = (n+2*r).choose (n+r-p.val)*1 := by simp
      _ ≤ _ := Nat.mul_le_mul_left _ hd
  exact (lt_irrefl _ (hbound.trans_lt (hterm.trans_lt hsmall)))

/-- Removing the already solved outer shell of weights increases the
permitted auxiliary defect; only unresolved middle weights count. -/
theorem balanced_padding_inner_binomial (n r s p : ℕ) (hs : 2*s≤n)
    (hp : s≤p ∧ p≤n-s) :
    (n+2*r).choose (r+s) ≤ (n+2*r).choose (n+r-p) := by
  have h := balanced_padding_binomial (n-2*s) (r+s) (p-s) (by omega)
  have hN : n-2*s+2*(r+s)=n+2*r := by omega
  have hq : n-2*s+(r+s)-(p-s)=n+r-p := by omega
  rw [hN,hq] at h
  exact h

/-- A single rank estimate can allow a larger defect when already
established source theorems cover the outer shell of weights. -/
theorem all_weights_of_inner_shell_defect (n r s : ℕ) (D : Fin (n+1) → ℕ)
    (hs : 2*s≤n)
    (hknown : ∀ p, p.val<s ∨ n-s<p.val → D p=0)
    (hsmall : (∑ p : Fin (n+1), (n+2*r).choose (n+r-p.val)*D p) <
      (n+2*r).choose (r+s)) :
    ∀ p, D p=0 := by
  intro p
  by_cases houter : p.val<s ∨ n-s<p.val
  · exact hknown p houter
  · by_contra hn
    have hm := balanced_padding_inner_binomial n r s p.val hs (by omega)
    have hd : 1≤D p := Nat.one_le_iff_ne_zero.mpr hn
    have hterm :
        (n+2*r).choose (n+r-p.val)*D p ≤
          ∑ i : Fin (n+1), (n+2*r).choose (n+r-i.val)*D i :=
      Finset.single_le_sum
        (f := fun i : Fin (n+1) => (n+2*r).choose (n+r-i.val)*D i)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ p)
    have hbound : (n+2*r).choose (r+s) ≤ (n+2*r).choose (n+r-p.val)*D p := by
      calc
        _ ≤ (n+2*r).choose (n+r-p.val) := hm
        _ = (n+2*r).choose (n+r-p.val)*1 := by simp
        _ ≤ _ := Nat.mul_le_mul_left _ hd
    exact (lt_irrefl _ (hbound.trans_lt (hterm.trans_lt hsmall)))

/-- A genuine numerical pairing has a forbidden intermediate defect
interval, once full source rank implies full numerical rank. -/
theorem balanced_numerical_defect_gap (n r s : ℕ) (D : Fin (n+1) → ℕ)
    (Ndef : ℕ) (hs : 2*s≤n)
    (hknown : ∀ p, p.val<s ∨ n-s<p.val → D p=0)
    (hupper : (∑ p : Fin (n+1), (n+2*r).choose (n+r-p.val)*D p) ≤ Ndef)
    (hfull : (∀ p, D p = 0) → Ndef=0) :
    Ndef=0 ∨ (n+2*r).choose (r+s) ≤ Ndef := by
  by_cases h : (n+2*r).choose (r+s) ≤ Ndef
  · exact Or.inr h
  · apply Or.inl
    exact hfull (all_weights_of_inner_shell_defect n r s D hs hknown
      (hupper.trans_lt (Nat.lt_of_not_ge h)))

end BalancedPadding

#print axioms read_deposit
#print axioms graded_defect_lower_bound
#print axioms graded_defect_exact
#print axioms balanced_padding_binomial
#print axioms all_weights_of_balanced_defect
#print axioms balanced_padding_inner_binomial
#print axioms all_weights_of_inner_shell_defect
#print axioms balanced_numerical_defect_gap
end GSTOwnerGradedDefectAmplification
