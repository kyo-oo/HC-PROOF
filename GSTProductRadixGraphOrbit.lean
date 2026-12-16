import GSTCoprimeWaveFusion
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# GST product radix forward-graph orbit

The geometric application is a product of projective spaces with a finite
coordinate-power map of degree 2^(B^i) on factor i. Its forward pushforward
on a hyperplane monomial with exponent a has eigenvalue
2^(sum_i (n_i-a_i)*B^i). The exponent is the complementary GST radix address.
This file proves the entire arithmetic separation and single-fold span
calculation. Actual scheme and cohomology identifications are scoped in the
accompanying geometric derivation.
-/

noncomputable section
open scoped Polynomial BigOperators
open GSTCoprimeWaveFusion

namespace GSTProductRadixGraphOrbit

def radixAddress {r : ℕ} (B : ℕ) (a : Fin r → ℕ) : ℕ :=
  ∑ i : Fin r, a i * B ^ (i : ℕ)

theorem radixAddress_eq_ofDigits {r : ℕ} (B : ℕ) (a : Fin r → ℕ) :
    radixAddress B a = Nat.ofDigits B (List.ofFn a) := by
  induction r with
  | zero => simp [radixAddress]
  | succ r ih =>
    rw [radixAddress, Fin.sum_univ_succ, List.ofFn_succ, Nat.ofDigits_cons]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    rw [← ih (fun i => a i.succ), radixAddress, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem radixAddress_injective {r B : ℕ} (hB : 1 < B) (n : Fin r → ℕ)
    (hn : ∀ i, n i < B) :
    Function.Injective (fun a : {a : Fin r → ℕ // ∀ i, a i ≤ n i} =>
      radixAddress B a.1) := by
  intro a b hab
  apply Subtype.ext
  have hList : List.ofFn a.1 = List.ofFn b.1 := by
    apply Nat.ofDigits_inj_of_len_eq hB (by simp)
    · intro l hl
      rw [List.mem_ofFn] at hl
      obtain ⟨i, rfl⟩ := hl
      exact lt_of_le_of_lt (a.2 i) (hn i)
    · intro l hl
      rw [List.mem_ofFn] at hl
      obtain ⟨i, rfl⟩ := hl
      exact lt_of_le_of_lt (b.2 i) (hn i)
    · simpa only [radixAddress_eq_ofDigits] using hab
  exact List.ofFn_injective hList

/-- Complementary exponents encode forward pushforward, rather than
pullback. All degrees can be realized by monomial projective self-maps. -/
def forwardEigenvalue {r : ℕ} (B : ℕ) (n a : Fin r → ℕ) : ℚ :=
  (2 : ℚ) ^ radixAddress B (fun i => n i - a i)

theorem forwardEigenvalue_injective {r B : ℕ} (hB : 1 < B)
    (n : Fin r → ℕ) (hn : ∀ i, n i < B) :
    Function.Injective (fun a : {a : Fin r → ℕ // ∀ i, a i ≤ n i} =>
      forwardEigenvalue B n a.1) := by
  intro a b he
  have hpow : radixAddress B (fun i => n i - a.1 i) =
      radixAddress B (fun i => n i - b.1 i) := by
    apply (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective
    exact he
  have hsub := radixAddress_injective hB n hn
    (a₁ := ⟨fun i => n i - a.1 i, fun i => Nat.sub_le ..⟩)
    (a₂ := ⟨fun i => n i - b.1 i, fun i => Nat.sub_le ..⟩) hpow
  apply Subtype.ext
  funext i
  have hi := congrArg (fun a : {a : Fin r → ℕ // ∀ i, a i ≤ n i} => a.1 i) hsub
  change n i - a.1 i = n i - b.1 i at hi
  have ha := a.2 i
  have hb := b.2 i
  omega

theorem forwardEigenvalue_eq_product {r : ℕ} (B : ℕ) (n a : Fin r → ℕ) :
    forwardEigenvalue B n a =
      ∏ i : Fin r, ((2 : ℚ) ^ (B ^ (i : ℕ))) ^ (n i - a i) := by
  unfold forwardEigenvalue radixAddress
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul, Nat.mul_comm]

/-- Any finite collection of distinct bounded multi-indices is simultaneously
separated by one forward graph. The seed is the sum of the coordinate
classes (in geometry these are actual product linear-subspace cycles). -/
theorem product_radix_seed_cyclic
    {M : Type*} [AddCommGroup M] [Module ℚ M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r B : ℕ} (hB : 1 < B) (n : Fin r → ℕ) (hn : ∀ i, n i < B)
    (a : ι → {a : Fin r → ℕ // ∀ i, a i ≤ n i}) (ha : Function.Injective a)
    (basis : Module.Basis ι ℚ M) (T : Module.End ℚ M)
    (hdiag : ∀ i, T (basis i) = forwardEigenvalue B n (a i).1 • basis i) :
    waveSpan T (∑ i, basis i) = ⊤ := by
  let lam : ι → ℚ := fun i => forwardEigenvalue B n (a i).1
  let f : ι → ℚ[X] := fun i => Polynomial.X - Polynomial.C (lam i)
  have hf : ∀ i, Polynomial.aeval T (f i) (basis i) = 0 := by
    intro i
    simp [f, lam, hdiag]
  have hinj : Function.Injective lam := (forwardEigenvalue_injective hB n hn).comp ha
  have hc : ∀ i j, i ≠ j → IsCoprime (f i) (f j) := by
    intro i j hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr (fun he => hij (hinj he))).isUnit
  apply fused_wave_eq_top T basis f hf hc
  apply top_unique
  rw [← basis.span_eq]
  apply Submodule.span_le.mpr
  rintro x ⟨i, rfl⟩
  apply (le_iSup (fun i => waveSpan T (basis i)) i)
  simpa using pow_mem_waveSpan T (basis i) 0

/-- Native cycle return on the product monomial chart: one geometric seed,
one realized forward graph, all classes obtained by finite iteration. -/
theorem product_radix_native_orbit
    {A M : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup M] [Module ℚ M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r B : ℕ} (hB : 1 < B) (n : Fin r → ℕ) (hn : ∀ i, n i < B)
    (a : ι → {a : Fin r → ℕ // ∀ i, a i ≤ n i}) (ha : Function.Injective a)
    (basis : Module.Basis ι ℚ M) (T : Module.End ℚ M)
    (hdiag : ∀ i, T (basis i) = forwardEigenvalue B n (a i).1 • basis i)
    (cl : A →ₗ[ℚ] M) (N : Module.End ℚ A)
    (hcomm : ∀ z, cl (N z) = T (cl z)) (atom : ι → A)
    (hatom : ∀ i, cl (atom i) = basis i) :
    waveSpan T (cl (∑ i, atom i)) = ⊤ ∧ Function.Surjective cl := by
  have hspan : waveSpan T (cl (∑ i, atom i)) = ⊤ := by
    rw [map_sum]
    simp only [hatom]
    exact product_radix_seed_cyclic hB n hn a ha basis T hdiag
  refine ⟨hspan, ?_⟩
  intro x
  apply native_waveSpan_le_range cl N T hcomm (∑ i, atom i)
  rw [hspan]
  trivial

/-- Explicit finite polynomial that extracts one sector from a mixed seed. -/
def sectorProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℚ) (i : ι) : ℚ[X] :=
  ∏ j ∈ Finset.univ.erase i,
    Polynomial.C ((lam i - lam j)⁻¹) * (Polynomial.X - Polynomial.C (lam j))

theorem sectorProjector_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℚ) (hl : Function.Injective lam) (i k : ι) :
    (sectorProjector lam i).eval (lam k) = if i = k then 1 else 0 := by
  unfold sectorProjector
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  split
  · rename_i h
    subst k
    apply Finset.prod_eq_one
    intro j hj
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (fun he =>
      (Finset.mem_erase.mp hj).1 (hl he).symm))
  · rename_i h
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ k⟩)
    simp

/-- The unified native equation gives the exact prescribed rational target
from a single mixed source, without searching for target cycles. -/
theorem native_projector_equation
    {A M : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup M] [Module ℚ M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cl : A →ₗ[ℚ] M) (N : Module.End ℚ A) (T : Module.End ℚ M)
    (hcomm : ∀ z, cl (N z) = T (cl z)) (z : A)
    (v : ι → M) (lam : ι → ℚ) (hl : Function.Injective lam)
    (hseed : cl z = ∑ i, v i) (heig : ∀ i, T (v i) = lam i • v i)
    (c : ι → ℚ) :
    cl (∑ i, c i • Polynomial.aeval N (sectorProjector lam i) z) = ∑ i, c i • v i := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, native_polynomial_return cl N T hcomm, hseed, map_sum]
  congr 1
  simp only [Module.End.aeval_apply_of_mem_apply_eq_smul (heig _),
    sectorProjector_eval lam hl]
  simp [ite_smul]

#print axioms sectorProjector_eval
#print axioms native_projector_equation
#print axioms radixAddress_eq_ofDigits
#print axioms radixAddress_injective
#print axioms forwardEigenvalue_injective
#print axioms forwardEigenvalue_eq_product
#print axioms product_radix_seed_cyclic
#print axioms product_radix_native_orbit

end GSTProductRadixGraphOrbit
