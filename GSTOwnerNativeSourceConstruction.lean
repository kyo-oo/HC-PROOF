import GSTOwnerBottSupportLanding
import Mathlib.Data.ZMod.Basic

/-!
# R4-IND-1r — the owner's native source datum (tight extraction)

Paper-math first. The owner's Bott-support landing
(`GSTOwnerBottSupportLanding.lean`) already fixes an INTEGRAL source
constellation at finite coefficients, in and around
`source_of_projected_support_batch` (:142-163):

* a fixed integralized Hodge projection `P : H →+ (Fin c → ℤ)` (:145);
* native source columns `Z : Fin c → A` (:146);
* integral support carries `x b e : Fin c → H` (:146), bound by the
  carry law `b j = ell^(t j) • x j + ell^(ν j) • e j` (:152);
* per-column prime-power budgets `t ν : Fin c → ℕ` (:147);
* a prime-unit multiplier `d : ℤ`, invertible mod `ell` (:148, `hd`);
* an upper-triangular integral receipt matrix `R : Matrix (Fin c) (Fin c) ℤ`
  (:149-151);
* the finite read `cl : A →ₗ[ℚ] (Fin c → ℚ)` (:145), which reads the
  INTEGRAL receipts: `cl (Z j) i = (P (b j) i : ℚ)` (:154).

`OwnerSourceDatum` below is exactly that constellation — every field is
the owner's own map/value, cited by line. The landing law
(`owner_native_source_landing`) is the owner's own theorem
`source_of_projected_support_batch` re-indexed through the datum: one
application, nothing added, no surjectivity assumed inside the datum.

Coefficient doctrine (BRIEF, mandatory layer separation) is respected by
the datum's own shape: the integral projection `P` and the integral
matrix `R` live over `ℤ` (AddCommGroup layer), the prime-unit test on
`d` and the triangularity tests on `R` live over `ZMod ell` (finite
coefficient layer), and only then is the read `cl` taken over `ℚ`.
Nothing here rationalizes the source before production.

The remaining input is NOT smuggled in: `OwnerExactnessGap` restates, as
an unproved `def`, the owner's own exactness shape
`∀ b, delta b = 0 → ∃ a, red a = b` — the `hexact` premise of the
owner's lifting theorems `lift_after_torsion_kill` (:31-36),
`integral_support_carry` (:51-62) and `charge_kernel_has_integral_reads`
(:465-472) — i.e. the integral chart exactness at arbitrary worlds
(BRIEF, "named open input 1"). Its geometric content is exactly what
remains to be produced; this module only names it.
-/

universe u v

namespace GSTOwnerNativeSource

/-- The owner's integral native-source constellation, extracted verbatim
from `GSTOwnerBottSupportLanding.source_of_projected_support_batch`
(GSTOwnerBottSupportLanding.lean:142-154). Every field is an owner map
or owner value at integral/finite coefficients; no surjectivity or
exactness is baked into the datum. -/
structure OwnerSourceDatum (A : Type u) (H : Type v)
    [AddCommGroup A] [Module ℚ A] [AddCommGroup H] (c : ℕ) where
  /-- The finite read on the native columns (`cl`,
  GSTOwnerBottSupportLanding.lean:145). Rational, but only AFTER the
  integral receipts `P (b j)` are produced. -/
  cl : A →ₗ[ℚ] (Fin c → ℚ)
  /-- The fixed integralized Hodge projection (`P`, :145). -/
  P : H →+ (Fin c → ℤ)
  /-- The native source columns (`Z`, :146). -/
  Z : Fin c → A
  /-- Integral support carry columns (`x`, :146). -/
  x : Fin c → H
  /-- Landed support elements (`b`, :146). -/
  b : Fin c → H
  /-- Residual budget columns (`e`, :146). -/
  e : Fin c → H
  /-- Per-column smooth torsion budgets (`t`, :147). -/
  t : Fin c → ℕ
  /-- Per-column modulus budgets (`ν`, :147). -/
  ν : Fin c → ℕ
  /-- Prime-unit multiplier of the integralized projection (`d`, :148). -/
  d : ℤ
  /-- Upper-triangular integral receipt matrix (`R`, :149-151). -/
  R : Matrix (Fin c) (Fin c) ℤ

/-- The landing law, by the owner's own engine: an owner datum obeying
the owner's landing hypotheses (budget, unit, triangularity, carry,
projection, read) has surjective finite read. This is literally
`GSTOwnerBottSupportLanding.source_of_projected_support_batch`
(:142-163) with the datum's fields as its arguments — the owner's
theorem is the entire proof. -/
theorem owner_native_source_landing
    {A : Type u} {H : Type v} [AddCommGroup A] [Module ℚ A] [AddCommGroup H]
    (ell c v : ℕ) [Fact ell.Prime] (D : OwnerSourceDatum A H c)
    (hbudget : ∀ j, D.t j + v < D.ν j)
    (hd : (D.d : ZMod ell) ≠ 0)
    (hdiag : ∀ i, (D.R i i : ZMod ell) = 1)
    (htri : ∀ i j, j < i → (D.R i j : ZMod ell) = 0)
    (hcarry : ∀ j, D.b j = ((ell : ℤ) ^ D.t j) • D.x j + ((ell : ℤ) ^ D.ν j) • D.e j)
    (hproj : ∀ i j, D.P (D.x j) i = (ell : ℤ) ^ v * D.d * D.R i j)
    (hZ : ∀ i j, D.cl (D.Z j) i = (D.P (D.b j) i : ℚ)) :
    Function.Surjective D.cl :=
  GSTOwnerBottSupportLanding.source_of_projected_support_batch ell c v
    D.cl D.P D.Z D.x D.b D.e D.t D.ν hbudget D.d hd D.R hdiag htri hcarry hproj hZ

/-- The owner-side form of the remaining input — stated, NOT proved.
Every zero-charge class on the integral support is an actual owner
read. This is precisely the `hexact` premise consumed by the owner's
own lifting theorems (`lift_after_torsion_kill`,
GSTOwnerBottSupportLanding.lean:31-36; `integral_support_carry`,
:51-62; `charge_kernel_has_integral_reads`, :465-472): the integral
chart exactness at arbitrary worlds (BRIEF, "named open input 1").
Naming it is bookkeeping, not progress; discharging it is the
geometric obligation that remains. -/
def OwnerExactnessGap {A B T : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup T] (ownerRead : A →+ B) (ownerCharge : B →+ T) : Prop :=
  ∀ b : B, ownerCharge b = 0 → ∃ a : A, ownerRead a = b

#print axioms owner_native_source_landing
#print axioms OwnerExactnessGap

end GSTOwnerNativeSource
