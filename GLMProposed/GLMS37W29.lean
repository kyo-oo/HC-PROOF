/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W29)

# The nonsplit law (task D.29)

Abstract content of DOT `research/proof-assembly/gst-auto-runs/2027-01-01-1023-ist.md` §4
"Actual local nonfactorial/contact gate", :67:

  "Thus genuine Cl(R)↪Z via a−b, torsionfree, Q-Cartier iff zero. [...] If nonsplit Galois
   orientation swaps rulings any κ-defined line has a=b ⇒ factorial at generic ordinary node.
   Split orientation does not imply nonzero Cl."

At a generic ordinary node the class group injects into ℤ through the ruling contact `a - b`.
Over the split form the two rulings are base-defined and their contacts `a - b`, `b - a` are
base-rational and cancel in the total class.  Over a nonsplit form the Galois action swaps
the rulings, so it negates the contact; a base-defined contact is also fixed, hence zero.
This file isolates that abstract algebraic core.  Mathlib only; never compiled here.
-/

import Mathlib

open Polynomial

namespace GLMS37W29

/-- (a) An integer equal to its own negative is zero. -/
theorem fixed_and_negated_eq_zero {c : ℤ} (h : c = -c) : c = 0 := by
  linarith

/-- (b) Nonsplit contact law.  `σ` is the nontrivial Galois action on the contact group:
`hσ` says the orientation is swapped (the contact is negated), `hfix` says the contact is
defined over the base field (fixed).  Then the contact is zero. -/
theorem nonsplit_contact_zero (σ : ℤ → ℤ) (contact : ℤ)
    (hσ : σ contact = -contact) (hfix : σ contact = contact) : contact = 0 :=
  fixed_and_negated_eq_zero (hfix.symm.trans hσ)

/-- An additive action is additive on differences. -/
theorem sub_action_of_add (σ : ℤ → ℤ) (hadd : ∀ x y : ℤ, σ (x + y) = σ x + σ y)
    (x y : ℤ) : σ (x - y) = σ x - σ y := by
  have h : σ (x - y) + σ y = σ x := by
    rw [← hadd (x - y) y, sub_add_cancel]
  linarith

/-- If `σ` interchanges the two ruling multiplicities, it negates the contact `a - b`. -/
theorem contact_negated_of_swap (σ : ℤ → ℤ) (hadd : ∀ x y : ℤ, σ (x + y) = σ x + σ y)
    (a b : ℤ) (hswap : σ a = b ∧ σ b = a) : σ (a - b) = -(a - b) := by
  rw [sub_action_of_add σ hadd a b, hswap.1, hswap.2]
  ring

/-- Nonsplit law, ruling form (DOT 1023 :67): a swapped orientation forces every base-defined
line to have equal ruling multiplicities, i.e. zero contact — "factorial at generic ordinary
node".  `hdef` is the base-definedness of the contact class. -/
theorem nonsplit_rulings_equal (σ : ℤ → ℤ) (hadd : ∀ x y : ℤ, σ (x + y) = σ x + σ y)
    (a b : ℤ) (hswap : σ a = b ∧ σ b = a) (hdef : σ (a - b) = a - b) : a - b = 0 :=
  nonsplit_contact_zero σ (a - b) (contact_negated_of_swap σ hadd a b hswap) hdef

/-- (c) Split form: the rulings `X - 1` and `X + 1` are defined over ℚ. -/
theorem split_form : ((X - 1) * (X + 1) : ℚ[X]) = X ^ 2 - 1 := by
  ring

/-- The split form has its two rational points. -/
theorem split_form_has_rational_points :
    (1 : ℚ) ^ 2 - 1 = 0 ∧ (-1 : ℚ) ^ 2 - 1 = 0 := by
  constructor <;> norm_num

/-- Nonsplit form `X ^ 2 + 1`: no rational point, so the two rulings are conjugate over
ℚ(i) and neither is defined over ℚ.  (Irreducibility of `X ^ 2 + 1` over ℚ is the standard
corollary of a quadratic having no root; the Mathlib route was not verifiable by grep in
this sandbox, so the no-root fact itself — the fact that matters — is proved directly.) -/
theorem nonsplit_form_no_root : ∀ x : ℚ, x ^ 2 + 1 ≠ 0 := by
  intro x hx
  have h1 : 0 ≤ x ^ 2 := sq_nonneg x
  linarith

/-- Factor form of the same fact: the nonsplit form has no monic rational linear factor. -/
theorem nonsplit_form_no_linear_factor (r : ℚ) :
    ¬ ((X + C r) ∣ (X ^ 2 + 1 : ℚ[X])) := by
  rintro ⟨q, hq⟩
  have h := congrArg (fun f : ℚ[X] => f.eval (-r)) hq
  have hroot : (-r) ^ 2 + 1 = 0 := by
    simpa [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_one] using h
  exact nonsplit_form_no_root (-r) hroot

/-- (d) Over the split form the two ruling contacts `a - b` and `b - a` are base-rational and
cancel in the total class.  A nonsplit incidence instead makes each contact zero individually
(`nonsplit_contact_zero`), so the nonfactoriality signal disappears: DOT's "factorial at
generic ordinary node".  Either way no base-defined nonzero contact survives. -/
theorem split_cancellation (a b : ℤ) : (a - b) + (b - a) = 0 := by
  ring

#print axioms fixed_and_negated_eq_zero
#print axioms nonsplit_contact_zero
#print axioms sub_action_of_add
#print axioms contact_negated_of_swap
#print axioms nonsplit_rulings_equal
#print axioms split_form
#print axioms split_form_has_rational_points
#print axioms nonsplit_form_no_root
#print axioms nonsplit_form_no_linear_factor
#print axioms split_cancellation

end GLMS37W29
