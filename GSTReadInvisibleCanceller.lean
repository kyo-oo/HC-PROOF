import GSTOwnerBottSupportLanding
import GSTOwnerPrimeNativeBatch
import Mathlib.Tactic.Abel

/-!
# GST read-invisible geometric charge cancellers (execution-order item 5)

An independent source-existence construction for the Universal GST
Hypothesis: pairs of modular classes with EQUAL reads and OPPOSITE
Bockstein charges on the SAME support.  Their SUM is charge-free, hence
recyclable, hence — by the owner's recycling law
(`GSTOwnerBottSupportLanding.lean`, lines 447-472) — carries an integral
source.  Their DIFFERENCE is read-invisible (read zero) and carries the
explicit doubled charge receipt `delta (b - b') = (2:ℤ) • delta b`; in a
2-torsion charge space the difference is itself charge-free, hence a
nonzero read-invisible recyclable direction whenever the pair is
nondegenerate.

## The canceller mechanism in plain language

A modular support class `b` is visible to the finite-coefficient read
`r` and carries a genuine torsion Bockstein charge `delta b`.  The
owner's recycling law says: a read class has an integral source exactly
when its charge can be cancelled by a read-zero class.  A canceller pair
is a symmetric supply of such cancellations: `b` and `b'` read the same,
so their difference is invisible to `r`, and their charges are opposite,
so their sum is free of charge.  Consequently:

* the sum `b + b'` is charge-free, so `hexact` produces an actual
  integral source `a` with `red a = b + b'` (a new ordinary cycle
  source — no triangular batch, no window, no capacity count);
* the difference `b - b'` is read-invisible with charge receipt
  `(2:ℤ) • delta b`, and in 2-torsion charge spaces it is a fully
  recyclable nonzero read-zero class.

## The conjugation engine (the geometric supply of pairs)

Deck conjugation on correspondences pairs letters of the support while
preserving the read and negating the charge; this is the abstract face
of the orbit machinery of the corpus (see `GSTPersistentHilbertReturn`,
`orbit_eq_frame` / `orbit_span_eq_frame`: the orbit of a realized
successor is the finite frame spanned by the letters).  We do NOT
formalize the geometric involution itself; we isolate exactly the
abstract engine a geometric application must supply: an additive
involution `sigma` with `r (sigma b) = r b` (read invariance) and
`delta (sigma b) = -delta b` (charge antisymmetry).  Every letter `b`
then forms a canceller pair with its conjugate `sigma b`, so the whole
conjugation orbit supplies integral sources `b + sigma b` with doubled
read, and — in 2-torsion charge spaces — nonzero read-invisible
sources `b - sigma b` at every non-fixed letter.

## Why this is an INDEPENDENT source-existence route

The construction uses no modular triangular batch
(`GSTOwnerPrimeNativeBatch`), no window law, and no capacity count.  Its
only inputs are the additive recycling law (charge-free read classes
have integral sources) and the conjugation symmetry of the charge.  It
therefore constitutes a second, orthogonal producer of integral cycle
sources.

## Layer ledger (coefficient doctrine)

* `A` — the integral source lattice (actual cycle group, `AddCommGroup`
  only, no rational structure);
* `B` — the finite-coefficient support carrying the modular classes;
* `F` — the read space (e.g. `H^k(X, F_ell)`), `AddCommGroup` only;
* `T` — the genuine torsion Bockstein charge space;
* `red : A →+ B` the reduction, `r : B →+ F` the read,
  `delta : B →+ T` the torsion Bockstein charge.

All maps are additive homomorphisms; the proofs below never use a
rational or `ZMod`-module structure, exactly as in the owner's charge
recycling section (`GSTOwnerBottSupportLanding.lean:447-460`, whose
linear-map proof never used the `K`-structure and is ported here
additively).
-/

noncomputable section
namespace GSTReadInvisibleCanceller

section Canceller

variable {A B F T : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup F] [AddCommGroup T]

/-- The additive port of the owner recycling law
(`GSTOwnerBottSupportLanding.lean:447-460`): a read class has an
integral source if and only if its charge can be cancelled by a
read-zero class.  The owner's proof used only additivity, so the
statement holds verbatim for additive homomorphisms. -/
theorem integral_read_iff_charge_recycled_additive
    (red : A →+ B) (r : B →+ F) (delta : B →+ T)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (b : B) :
    (∃ a, r (red a) = r b) ↔ ∃ w : B, r w = 0 ∧ delta w = delta b := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨b - red a,?_,?_⟩
    · rw [map_sub,ha,sub_self]
    · rw [map_sub,hzero,sub_zero]
  · rintro ⟨w,hw,hd⟩
    obtain ⟨a,ha⟩ := hexact (b-w) (by rw [map_sub,hd,sub_self])
    exact ⟨a,by rw [ha,map_sub,hw,sub_zero]⟩

/-- A canceller pair: two modular support classes on the same support
with EQUAL finite-coefficient reads and OPPOSITE Bockstein charges.
The equal reads make the difference read-invisible; the opposite
charges make the sum charge-free and hence recyclable. -/
def CancellerPair (r : B →+ F) (delta : B →+ T) (b b' : B) : Prop :=
  r b = r b' ∧ delta b = -delta b'

/-- The sum of a canceller pair is charge-free: the opposite charges
cancel. -/
theorem canceller_sum_charge_free (r : B →+ F) (delta : B →+ T)
    {b b' : B} (h : CancellerPair r delta b b') :
    delta (b + b') = 0 := by
  obtain ⟨-, hd⟩ := h
  rw [map_add, hd]
  abel

/-- The canceller law: the sum of a canceller pair is recyclable, so
it has an integral source whose read is the sum of the two reads.  This
is the owner recycling law applied to the charge-free sum; no batch,
window, or capacity input is used. -/
theorem canceller_sum_recycles (red : A →+ B) (r : B →+ F) (delta : B →+ T)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    {b b' : B} (h : CancellerPair r delta b b') :
    ∃ a : A, r (red a) = r b + r b' := by
  obtain ⟨a,ha⟩ := hexact (b + b') (canceller_sum_charge_free r delta h)
  exact ⟨a,by rw [ha,map_add]⟩

/-- The read-invisible face: the difference of a canceller pair is
invisible to the finite-coefficient read. -/
theorem canceller_difference_read_zero (r : B →+ F) (delta : B →+ T)
    {b b' : B} (h : CancellerPair r delta b b') :
    r (b - b') = 0 := by
  obtain ⟨hr, -⟩ := h
  rw [map_sub, hr, sub_self]

/-- The charge receipt of a read-invisible difference: opposite charges
DOUBLE on the difference.  A read-invisible difference is therefore not
charge-free in general — its charge is exactly twice the charge of the
first letter. -/
theorem canceller_difference_charge (r : B →+ F) (delta : B →+ T)
    {b b' : B} (h : CancellerPair r delta b b') :
    delta (b - b') = (2:ℤ) • delta b := by
  obtain ⟨-, hd⟩ := h
  rw [two_smul ℤ (delta b), map_sub, hd]
  abel

/-- Combined receipt for the difference of a canceller pair: read zero,
charge doubled. -/
theorem canceller_difference_receipt (r : B →+ F) (delta : B →+ T)
    {b b' : B} (h : CancellerPair r delta b b') :
    r (b - b') = 0 ∧ delta (b - b') = (2:ℤ) • delta b :=
  ⟨canceller_difference_read_zero r delta h, canceller_difference_charge r delta h⟩

/-- The pair-nondegeneracy factory: a nondegenerate canceller pair
(`b ≠ b'`) yields a NONZERO read-zero class — a read-invisible
direction on the support. -/
theorem canceller_difference_nonzero (r : B →+ F) (delta : B →+ T)
    {b b' : B} (h : CancellerPair r delta b b') (hne : b ≠ b') :
    b - b' ≠ 0 ∧ r (b - b') = 0 := by
  refine ⟨?_, canceller_difference_read_zero r delta h⟩
  intro h0
  exact hne (sub_eq_zero.mp h0)

/-- The 2-torsion corollary: when the charge space is 2-torsion, the
doubled charge receipt vanishes, so the difference of a nondegenerate
canceller pair is a nonzero, read-invisible, charge-free class, and the
recycling law promotes it to an actual NONZERO integral source cycle
that is invisible to the read and free of charge. -/
theorem canceller_difference_recycles_two_torsion
    (red : A →+ B) (r : B →+ F) (delta : B →+ T)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (h2 : ∀ t : T, (2:ℤ) • t = 0)
    {b b' : B} (h : CancellerPair r delta b b') (hne : b ≠ b') :
    ∃ a : A, red a = b - b' ∧ red a ≠ 0 ∧ r (red a) = 0 ∧ delta (red a) = 0 := by
  have hcharge : delta (b - b') = 0 := by
    rw [canceller_difference_charge r delta h]
    exact h2 (delta b)
  obtain ⟨a,ha⟩ := hexact (b - b') hcharge
  refine ⟨a, ha, ?_, ?_, hzero a⟩
  · intro h0
    exact hne (sub_eq_zero.mp (ha.symm.trans h0))
  · rw [ha]
    exact canceller_difference_read_zero r delta h

/-- End-to-end cycle birth: a canceller pair produces the actual
integral source cycle `a` whose reduction is the charge-free sum, with
the read receipt (the sum of the two reads) and the charge-freeness
receipt (charges of integral sources vanish).  At the geometric
instantiation `A` is the actual cycle group, so this is the literal
birth of a new ordinary cycle source from read-invisible cancellers. -/
theorem canceller_cycle_birth (red : A →+ B) (r : B →+ F) (delta : B →+ T)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    {b b' : B} (h : CancellerPair r delta b b') :
    ∃ a : A, red a = b + b' ∧ r (red a) = r b + r b' ∧ delta (red a) = 0 := by
  obtain ⟨a,ha⟩ := hexact (b + b') (canceller_sum_charge_free r delta h)
  exact ⟨a, ha, by rw [ha,map_add], hzero a⟩

end Canceller

section Conjugation

variable {A B F T : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup F] [AddCommGroup T]

/-- A deck conjugation: an additive involution `sigma` of the modular
support that preserves every finite-coefficient read (`read`) and
antisymmetrizes every Bockstein charge (`charge`).

This is the abstract engine behind the deck/orbit machinery of the
corpus (compare `GSTPersistentHilbertReturn.orbit_eq_frame` and
`orbit_span_eq_frame`, where the orbit of a realized successor is the
finite frame spanned by the letters): conjugation permutes the letters
of the support in orbits of length at most two while keeping the read
and flipping the sign of the charge.  The geometric involution itself
is NOT formalized here; a geometric application must supply `sigma`
together with the two laws below. -/
structure DeckConjugation (r : B →+ F) (delta : B →+ T) (sigma : B →+ B) : Prop where
  /-- The involution law: conjugation is its own inverse. -/
  invol : ∀ b, sigma (sigma b) = b
  /-- Read invariance: conjugation is invisible to the finite-coefficient
  read. -/
  read : ∀ b, r (sigma b) = r b
  /-- Charge antisymmetry: conjugation negates the Bockstein charge. -/
  charge : ∀ b, delta (sigma b) = -delta b

/-- Every letter forms a canceller pair with its conjugate: conjugation
preserves the read and negates the charge, which is exactly the
canceller pair condition. -/
theorem conjugation_pairs (r : B →+ F) (delta : B →+ T) (sigma : B →+ B)
    (h : DeckConjugation r delta sigma) (b : B) :
    CancellerPair r delta b (sigma b) := by
  refine ⟨(h.read b).symm, ?_⟩
  rw [h.charge b]
  abel

/-- The conjugation supply: for EVERY letter `b` the conjugate sum
`b + sigma b` has an integral source whose read is the doubled read
`(2:ℤ) • r b`.  This is the canceller law composed with the conjugation
pair factory (composition 2 of the brief). -/
theorem conjugation_supply (red : A →+ B) (r : B →+ F) (delta : B →+ T)
    (sigma : B →+ B) (h : DeckConjugation r delta sigma)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b) (b : B) :
    ∃ a : A, r (red a) = (2:ℤ) • r b := by
  obtain ⟨a,ha⟩ :=
    canceller_sum_recycles red r delta hexact (conjugation_pairs r delta sigma h b)
  refine ⟨a, ?_⟩
  rw [ha, h.read b, ← two_smul ℤ (r b)]

/-- The conjugate sum is fixed by the involution: the recycled charge-free
class lies on the fixed locus of the conjugation. -/
theorem conjugation_sum_fixed (r : B →+ F) (delta : B →+ T) (sigma : B →+ B)
    (h : DeckConjugation r delta sigma) (b : B) :
    sigma (b + sigma b) = b + sigma b := by
  rw [map_add, h.invol, add_comm]

/-- Read-invisible supply: in a 2-torsion charge space, every NON-FIXED
letter (`sigma b ≠ b`) yields a nonzero integral source cycle that is
invisible to the read and free of charge.  The conjugation orbits are
read-symmetric and charge-antisymmetric, so their off-diagonal
differences are genuine read-invisible directions with integral
sources. -/
theorem conjugation_read_invisible_supply (red : A →+ B) (r : B →+ F)
    (delta : B →+ T) (sigma : B →+ B) (h : DeckConjugation r delta sigma)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (h2 : ∀ t : T, (2:ℤ) • t = 0)
    (b : B) (hfix : b ≠ sigma b) :
    ∃ a : A, red a = b - sigma b ∧ red a ≠ 0 ∧ r (red a) = 0 ∧ delta (red a) = 0 :=
  canceller_difference_recycles_two_torsion red r delta hzero hexact h2
    (conjugation_pairs r delta sigma h b) hfix

/-- The conjugation-flavoured cycle birth: for every letter, the
conjugate sum reduces to an actual integral source cycle with the
doubled read receipt and the charge-freeness receipt. -/
theorem conjugation_cycle_birth (red : A →+ B) (r : B →+ F) (delta : B →+ T)
    (sigma : B →+ B) (h : DeckConjugation r delta sigma)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b) (b : B) :
    ∃ a : A, red a = b + sigma b ∧ r (red a) = (2:ℤ) • r b ∧ delta (red a) = 0 := by
  obtain ⟨a, ha, hread, hcharge⟩ :=
    canceller_cycle_birth red r delta hzero hexact (conjugation_pairs r delta sigma h b)
  refine ⟨a, ha, ?_, hcharge⟩
  rw [hread, h.read b, ← two_smul ℤ (r b)]

end Conjugation

#check @CancellerPair
#check @DeckConjugation
#check @integral_read_iff_charge_recycled_additive
#check @canceller_sum_charge_free
#check @canceller_sum_recycles
#check @canceller_difference_read_zero
#check @canceller_difference_charge
#check @canceller_difference_receipt
#check @canceller_difference_nonzero
#check @canceller_difference_recycles_two_torsion
#check @canceller_cycle_birth
#check @conjugation_pairs
#check @conjugation_supply
#check @conjugation_sum_fixed
#check @conjugation_read_invisible_supply
#check @conjugation_cycle_birth

#print axioms integral_read_iff_charge_recycled_additive
#print axioms canceller_sum_charge_free
#print axioms canceller_sum_recycles
#print axioms canceller_difference_read_zero
#print axioms canceller_difference_charge
#print axioms canceller_difference_receipt
#print axioms canceller_difference_nonzero
#print axioms canceller_difference_recycles_two_torsion
#print axioms canceller_cycle_birth
#print axioms conjugation_pairs
#print axioms conjugation_supply
#print axioms conjugation_sum_fixed
#print axioms conjugation_read_invisible_supply
#print axioms conjugation_cycle_birth

end GSTReadInvisibleCanceller
