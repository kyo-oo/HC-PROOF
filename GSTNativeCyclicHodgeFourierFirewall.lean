import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-! The finite cyclic sheet firewall. Algebra only: no geometric period or
Hodge-class receipt is asserted or constructed by this module. -/

namespace GSTNativeCyclicHodgeFourierFirewall

open Polynomial
open scoped BigOperators

def characterRead {K : Type*} [Field K] {d : ℕ}
    (ζ : K) (c : Fin d → K) (l : ℕ) : K :=
  ∑ j : Fin d, c j * ζ ^ (l * j.val)

/-- All cyclic characters separate all sheet coefficients. -/
theorem allReads_zero {K : Type*} [Field K] {d : ℕ} (hd : 0 < d)
    (ζ : K) (hζ : IsPrimitiveRoot ζ d) (c : Fin d → K)
    (h : ∀ l : Fin d, characterRead ζ c l.val = 0) :
    ∀ j, c j = 0 := by
  classical
  let P : K[X] := ∑ j : Fin d, C (c j) * X ^ j.val
  have hcoeff (i : Fin d) : P.coeff i.val = c i := by
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      have hne : i.val ≠ j.val := fun e => hji (Fin.ext e.symm)
      simp [hne]
    · simp
  have hdeg : P.natDegree ≤ d - 1 := by
    dsimp [P]
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_X_pow_le (c j) j.val).trans (by omega)
  have hP : P = 0 := by
    by_contra hne
    let f : Fin d → K := fun j => ζ ^ j.val
    have hf : Function.Injective f := by
      intro i j hij
      exact Fin.ext (hζ.pow_inj i.isLt j.isLt hij)
    let Z : Finset K := Finset.univ.image f
    have hZ : Z.card = d := by
      simp [Z, Finset.card_image_of_injective _ hf]
    have hsubset : Z.val ⊆ P.roots := by
      intro x hx
      have hx' : x ∈ (Finset.univ : Finset (Fin d)).image f := by
        simpa [Z] using hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx'
      apply (mem_roots hne).2
      change P.eval (ζ ^ j.val) = 0
      simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, ← pow_mul]
      exact h j
    have hzdeg := card_le_degree_of_subset_roots hsubset
    omega
  intro j
  simpa [hP] using (hcoeff j).symm

/-- Nonzero real zero-sum combinations cannot evade all channels 2,...,d-1.
The conjugate root relation is a separate explicit input. -/
theorem realZeroSum_firewall {d : ℕ} (hd : 3 ≤ d)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ d)
    (hconj : (starRingEnd ℂ) ζ = ζ ^ (d - 1))
    (a : Fin d → ℝ)
    (hzero : ∑ j : Fin d, (a j : ℂ) = 0)
    (hoff : ∀ l : Fin d, 2 ≤ l.val →
      characterRead ζ (fun j => (a j : ℂ)) l.val = 0) :
    ∀ j, a j = 0 := by
  classical
  let c : Fin d → ℂ := fun j => (a j : ℂ)
  have hlast : characterRead ζ c (d - 1) = 0 :=
    hoff ⟨d - 1, by omega⟩ (by change 2 ≤ d - 1; omega)
  have hconjread : (starRingEnd ℂ) (characterRead ζ c 1) =
      characterRead ζ c (d - 1) := by
    simp [characterRead, c, hconj, ← pow_mul]
  have hfirst : characterRead ζ c 1 = 0 := by
    apply (starRingEnd ℂ).injective
    rw [hconjread, hlast, map_zero]
  have hall : ∀ l : Fin d, characterRead ζ c l.val = 0 := by
    intro l
    by_cases h0 : l.val = 0
    · simpa [characterRead, c, h0] using hzero
    by_cases h1 : l.val = 1
    · simpa [h1] using hfirst
    exact hoff l (by omega)
  intro j
  have hj := allReads_zero (by omega) ζ hζ c hall j
  have hj' : (a j : ℂ) = 0 := hj
  exact_mod_cast hj'

end GSTNativeCyclicHodgeFourierFirewall
