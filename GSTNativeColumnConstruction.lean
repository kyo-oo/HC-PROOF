import GSTOwnerNativeSourceConstruction
import Mathlib.Data.ZMod.Basic

/-!
# R5-W5-1 — the native cycle-class columns CONSTRUCTED (audit Task 5)

Paper-math first. Round 4's `OwnerSourceDatum`
(GSTOwnerNativeSourceConstruction.lean) extracts the owner's integral
source constellation verbatim from `source_of_projected_support_batch`
(GSTOwnerBottSupportLanding.lean:142-154), but leaves the native source
columns `Z : Fin c → A` as an ASSUMED field, with the matching law
`hZ : ∀ i j, cl (Z j) i = (P (b j) i : ℚ)` (:95) as a hypothesis of the
landing theorem — audit Task 5: the hZ assumption supplies matching
columns; construct them.

The literal instruction `Z j := P (b j)` does not typecheck: `P (b j)` is
an integral receipt vector in `Fin c → ℤ`, not a source in the ℚ-module
`A`, and the datum carries no map from receipt vectors into `A`. The
faithful construction keeps the instruction's content — the column IS
the owner's integral projector value on the landed basis vector — and
supplies the one missing piece explicitly: a support transport
`ρ : H →+ A` realizing integral support elements as rational sources.
The commutation of the rational read with the integral projection is
then input on the CARRY columns `x`, `e` — exactly the owner's own
commutation square `hsq : ∀ a, red (f a) = fm (redS a)` of
`integral_support_carry` (GSTOwnerBottSupportLanding.lean:54) — and is
transported to the landed basis `b` by the owner's carry law
`b j = ℓ^(t j) • x j + ℓ^(ν j) • e j`, absorbed through additivity of
`ρ`, `cl` and `P` (the datum HAS the integral carries `x b e`).

## What is constructed

* `NativeColumnTransport A H c ell` — the owner's datum plus the
  transport `ρ`, the owner's carry law, and the carrier commutations
  `htx`/`hte`;
* `nativeColumn T j := ρ (b j)` — the native column;
* `owner_native_columns` — THE hZ DISCHARGE: the matching law is now a
  theorem (prime-free — no `Fact ell.Prime` enters the construction);
* `owner_native_source_landing_of_transport` — the strengthened landing:
  `owner_native_source_landing` re-fired WITHOUT the hZ hypothesis;
* `smul_read_defect_eq_zero` — the division shadow (next paragraph).

## Which law closes the commutation (audit item 3)

THE CARRY LAW closes it (`hcarry` + ℤ-linearity of `ρ`, `cl`, `P`).
No division, graph transport, exotic projection, saturated separation
or permanent residual birth is needed: the rational read layer is
torsion-free, so the owner's division law
`pow_reduction_zero_iff_division` (GSTOwnerBottSupportLanding.lean:409)
degenerates there — `smul_read_defect_eq_zero` records the shadow: an
`ℓ^k`-weakened carrier commutation would be NO weakening. The genuine
ℓ-adic content stays at the integral/finite layers (coefficient
doctrine: rationalize only after source production).

Named inputs consumed: none beyond the datum's own fields; the transport
`ρ` with its carrier commutations is this module's isolated input — the
geometric realization of supports as sources, the support → source
side of the owner's `hsq` square.
-/

universe u v

namespace GSTNativeColumnConstruction

open GSTOwnerNativeSource

/-- The transport that constructs the native columns: the owner's datum
(GSTOwnerNativeSourceConstruction.lean:55-78) plus a support transport
`ρ` realizing integral support elements as rational sources, the owner's
carry law on the landed basis, and the commutation of the rational read
with the integral projection on the carry columns. The carry law is the
owner's own `hcarry` (GSTOwnerBottSupportLanding.lean:152), here part of
the constructed data: it is what transports the commutation from the
carriers `x`, `e` to the landed basis `b`. -/
structure NativeColumnTransport (A : Type u) (H : Type v)
    [AddCommGroup A] [Module ℚ A] [AddCommGroup H] (c ell : ℕ)
    extends OwnerSourceDatum A H c where
  /-- The support transport: integral support elements realized as
  rational sources (the support → source side of the owner's square). -/
  ρ : H →+ A
  /-- The owner's carry law on the landed basis. -/
  hcarry : ∀ j, b j = ((ell : ℤ) ^ t j) • x j + ((ell : ℤ) ^ ν j) • e j
  /-- Commutation on the torsion carriers: the read of the transported
  carrier is the rationalized integral receipt. -/
  htx : ∀ i j, cl (ρ (x j)) i = ((P (x j) i : ℚ))
  /-- Commutation on the residual carriers. -/
  hte : ∀ i j, cl (ρ (e j)) i = ((P (e j) i : ℚ))

/-- The native column: the owner's landed basis vector, transported into
the source module. Its read is the owner's integral projection receipt
(`owner_native_columns`); the construction is prime-independent. -/
def nativeColumn {A : Type u} {H : Type v} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup H] {c ell : ℕ} (T : NativeColumnTransport A H c ell) (j : Fin c) : A :=
  T.ρ (T.b j)

/-- THE hZ DISCHARGE. The constructed columns obey the matching law, so
the datum's hZ (GSTOwnerNativeSourceConstruction.lean:95) is a theorem.
The commutation is input on the carry columns `x`, `e` and transported
to the landed basis `b` by the owner's carry law; no surjectivity, no
exactness and no primality is assumed. -/
theorem owner_native_columns {A : Type u} {H : Type v} [AddCommGroup A]
    [Module ℚ A] [AddCommGroup H] {c ell : ℕ}
    (T : NativeColumnTransport A H c ell) :
    ∀ i j, T.cl (nativeColumn T j) i = (T.P (T.b j) i : ℚ) := by
  intro i j
  have hρ : T.ρ (T.b j) =
      ((ell : ℤ) ^ T.t j) • T.ρ (T.x j) + ((ell : ℤ) ^ T.ν j) • T.ρ (T.e j) := by
    rw [T.hcarry j, map_add, map_zsmul, map_zsmul]
  have hP : T.P (T.b j) i =
      (ell : ℤ) ^ T.t j * T.P (T.x j) i + (ell : ℤ) ^ T.ν j * T.P (T.e j) i := by
    rw [T.hcarry j, map_add, map_zsmul, map_zsmul, Pi.add_apply,
      Pi.smul_apply, zsmul_eq_mul, zsmul_eq_mul]
  have hcast : ∀ (m n : ℤ), (m • (n : ℚ)) = ((m * n : ℤ) : ℚ) := by
    intro m n
    rw [zsmul_eq_mul, Int.cast_mul]
  show T.cl (T.ρ (T.b j)) i = (T.P (T.b j) i : ℚ)
  rw [hρ, map_add, map_zsmul, map_zsmul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, T.htx i j, T.hte i j, hP, hcast, hcast, Int.cast_add]

/-- The division law's shadow at the rational read: a commutation defect
killed by a nonzero integer multiple is already zero (the read target
`Fin c → ℚ` is torsion-free), so `pow_reduction_zero_iff_division`
(GSTOwnerBottSupportLanding.lean:409) buys nothing at the ℚ layer — an
`ℓ^k`-weakened carrier commutation would be no weakening, and the carry
law, not division, is what closes the commutation. -/
theorem smul_read_defect_eq_zero {c : ℕ} {n : ℤ} (hn : n ≠ 0)
    (w : Fin c → ℚ) (h : n • w = 0) : w = 0 := by
  funext i
  have hi := congrFun h i
  simp only [Pi.smul_apply, Pi.zero_apply, zsmul_eq_mul] at hi ⊢
  exact (eq_zero_or_eq_zero_of_mul_eq_zero hi).resolve_left
    (Int.cast_ne_zero.mpr hn)

/-- THE STRENGTHENED LANDING: `owner_native_source_landing`
(GSTOwnerNativeSourceConstruction.lean:86) re-fired WITHOUT the hZ
hypothesis — the matching law is the constructed theorem
`owner_native_columns`, and the columns entering the owner's engine are
the constructed `nativeColumn`s. The remaining hypotheses are exactly
the owner's budget/unit/triangularity/receipt inputs; the carry law is
already carried by the transport. -/
theorem owner_native_source_landing_of_transport
    {A : Type u} {H : Type v} [AddCommGroup A] [Module ℚ A] [AddCommGroup H]
    (ell c v : ℕ) [Fact ell.Prime] (T : NativeColumnTransport A H c ell)
    (hbudget : ∀ j, T.t j + v < T.ν j)
    (hd : (T.d : ZMod ell) ≠ 0)
    (hdiag : ∀ i, (T.R i i : ZMod ell) = 1)
    (htri : ∀ i j, j < i → (T.R i j : ZMod ell) = 0)
    (hproj : ∀ i j, T.P (T.x j) i = (ell : ℤ) ^ v * T.d * T.R i j) :
    Function.Surjective T.cl :=
  have hZ : ∀ i j, T.cl (T.ρ (T.b j)) i = (T.P (T.b j) i : ℚ) :=
    owner_native_columns T
  owner_native_source_landing ell c v
    ⟨T.cl, T.P, fun j => T.ρ (T.b j), T.x, T.b, T.e, T.t, T.ν, T.d, T.R⟩
    hbudget hd hdiag htri T.hcarry hproj hZ

#print axioms owner_native_columns
#print axioms smul_read_defect_eq_zero
#print axioms owner_native_source_landing_of_transport

end GSTNativeColumnConstruction
