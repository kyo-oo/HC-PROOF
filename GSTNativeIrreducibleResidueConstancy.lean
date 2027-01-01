import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

namespace GSTNativeIrreducibleResidueConstancy
open Polynomial

variable {K : Type*} [Field K]

/-- Two polynomials having an actual common root in a field extension
    cannot furnish a nonzero Bezout constant. -/
theorem irreducible_dvd_of_common_root
    {E : Type*} [Field E] (f : K →+* E) (x : E)
    (P Q : K[X]) (hp : Irreducible P)
    (hP : P.eval₂ f x = 0) (hQ : Q.eval₂ f x = 0) : P ∣ Q := by
  by_contra hn
  obtain ⟨a,b,hab⟩ := (hp.coprime_iff_not_dvd).2 hn
  have h := congrArg (eval₂RingHom f x) hab
  change (a*P+b*Q).eval₂ f x = (1 : K[X]).eval₂ f x at h
  simpa [eval₂_add, eval₂_mul, hP, hQ] using h

/-- A residue read A/B that equals the ground-field constant m on one
    actual root of an irreducible factor equals m on every root of that
    factor where B is nonzero, including in a different extension.
    No topological connectedness or pre-assumed constant multiplicity. -/
theorem residue_constancy
    {E F : Type*} [Field E] [Field F]
    (f : K →+* E) (g : K →+* F) (x : E) (y : F)
    (P A B : K[X]) (m : K) (hp : Irreducible P)
    (hx : P.eval₂ f x = 0) (hy : P.eval₂ g y = 0)
    (hBx : B.eval₂ f x ≠ 0) (hBy : B.eval₂ g y ≠ 0)
    (hr : A.eval₂ f x / B.eval₂ f x = f m) :
    A.eval₂ g y / B.eval₂ g y = g m := by
  have h0 : (A - C m * B).eval₂ f x = 0 := by
    rw [eval₂_sub, eval₂_mul, eval₂_C, sub_eq_zero]
    exact (div_eq_iff hBx).1 hr
  obtain ⟨q,hq⟩ := irreducible_dvd_of_common_root f x P (A - C m * B) hp hx h0
  have h1 := congrArg (eval₂RingHom g y) hq
  change (A - C m * B).eval₂ g y = (P*q).eval₂ g y at h1
  rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_mul, hy, zero_mul, sub_eq_zero] at h1
  exact (div_eq_iff hBy).2 h1
end GSTNativeIrreducibleResidueConstancy
