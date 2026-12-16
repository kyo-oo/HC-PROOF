import GSTOwnerBottSupportLanding
import GSTOwnerPrimeNativeBatch
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp

/-!
# GST common-support integral packet (execution-order item 5)

The corpus (`GSTOwnerBottSupportLanding.lean:465-472`,
`charge_kernel_has_integral_reads`) shows that on a common support the
kernel of the charge composite already has integral reads. This module
builds the COMMON-SUPPORT INTEGRAL PACKET in the correct coefficient
layers, together with the index comparison (audit DEFECT 2).

## The common-support reading

The shared additive group `B` IS the common support: it is the read
space on which the integral cycles (`A`), the finite-coefficient reads
(`F`) and the torsion Bockstein charges (`T`) all meet, through

* `red : A →+ B` — the integral-cycle reduction into the support;
* `r : B →+ F` — the finite-coefficient read (e.g. `H^k(X, F_ell)`);
* `delta : B →+ T` — the genuine torsion Bockstein charge (`T` of
  ell-torsion in the geometric application);
* `hzero : ∀ a, delta (red a) = 0` — integral cycles are charge-free;
* `hexact : ∀ b, delta b = 0 → ∃ a, red a = b` — coefficient exactness
  at the support.

## Coefficient-layer ledger (audit DEFECT 1)

* `A`, `B`, `F`, `T` carry `AddCommGroup` structure only — NO
  `Module ℚ` anywhere. The support is never rationalized.
* The packet theorems (`packet_of_charge_kernel`,
  `packet_of_charge_kernel_family`, `differences_have_integral_reads`,
  `recyclable_directions_packet`) are pure additive-lattice statements:
  they are the exact additive ports of the corpus's charge-recycling
  equivalence (`GSTOwnerBottSupportLanding.lean:447-460`), whose proof
  never used the `ℚ`-structure.
* The index-comparison theorems keep the layers separate: the integral
  side is measured on `ℤ`-lattices (`read_scales`,
  `two_smul_not_surjective`), the rational side appears only on the
  OUTPUT side (`two_mul_surjective_rat`, illustrating why the defect is
  invisible after tensoring), and the finite-coefficient side is
  handled by integer congruence mod `ell` plus torsion
  (`denominator_invisible_mod_ell`, `denominator_invisible_zmod`).

## Why the packet is an integral-lattice statement

`packet_of_charge_kernel` produces an actual integral cycle `a : A`
whose read `r (red a)` equals the prescribed finite-coefficient value
`x : F`; nothing is produced inside `F` and no division is performed.
The equal-charge face (`differences_have_integral_reads`) shows that a
common support carrying letters of one common charge already yields
`c - 1` recyclable directions, each witnessed by an integral cycle.
-/

noncomputable section
namespace GSTCommonSupportPacket

section CommonSupport

variable {A B F T : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup F] [AddCommGroup T]

/-- Common support, additive layers: `B` is the shared support, `red`
the integral-cycle reduction, `r` the finite-coefficient read and
`delta` the torsion Bockstein charge. The two hypotheses mirror
`GSTOwnerBottSupportLanding.lean:447-460`; no `Module ℚ` structure is
present on any layer. -/
theorem integral_read_iff_charge_recycled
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
    obtain ⟨a,ha⟩ := hexact (b - w) (by rw [map_sub,hd,sub_self])
    exact ⟨a,by rw [ha,map_sub,hw,sub_zero]⟩

/-- THE PACKET THEOREM (additive port of
`GSTOwnerBottSupportLanding.lean:465-472`): on a common support, every
value of the read space lying in the kernel of the charge composite
`delta ∘ s` has an integral read. Layer: integral source lattice `A`
into the finite-coefficient read `F`; no coefficients are inverted. -/
theorem packet_of_charge_kernel
    (red : A →+ B) (r : B →+ F) (delta : B →+ T) (s : F →+ B)
    (hsection : ∀ x, r (s x) = x)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (x : F) (hx : delta (s x) = 0) :
    ∃ a : A, r (red a) = x := by
  obtain ⟨a,ha⟩ := hexact (s x) hx
  exact ⟨a,by rw [ha,hsection]⟩

/-- Packed form of the packet theorem: a whole family of
charge-free read values is carried by a single family of integral
cycles, coordinatewise. Layer: integral source lattice, finite
coefficient reads, choice only (`Classical.choice`). -/
theorem packet_of_charge_kernel_family
    (red : A →+ B) (r : B →+ F) (delta : B →+ T) (s : F →+ B)
    (hsection : ∀ x, r (s x) = x)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    {k : ℕ} (x : Fin k → F) (hx : ∀ j, delta (s (x j)) = 0) :
    ∃ a : Fin k → A, ∀ j, r (red (a j)) = x j := by
  choose a ha using fun j => hexact (s (x j)) (hx j)
  exact ⟨a,fun j => by rw [ha j,hsection]⟩

/-- THE EQUAL-CHARGE FACE: letters `b j` on the common support carrying
one common charge `t` have charge-free differences (one `map_sub`), so
every difference has an integral read on the common support. This is
the mechanism by which a common support with equal charges yields
`c - 1` recyclable directions. Layer: additive support and integral
sources only. -/
theorem differences_have_integral_reads
    (red : A →+ B) (r : B →+ F) (delta : B →+ T)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    {c : ℕ} (b : Fin c → B) (t : T) (hcharge : ∀ j, delta (b j) = t)
    (j j' : Fin c) :
    ∃ a : A, r (red a) = r (b j - b j') := by
  have hd : delta (b j - b j') = 0 := by
    rw [map_sub,hcharge j,hcharge j',sub_self]
  exact (integral_read_iff_charge_recycled red r delta hzero hexact
    (b j - b j')).mpr ⟨0, map_zero r, by rw [map_zero delta, hd]⟩

/-- Packed recyclable directions: fixing a base letter `j₀`, all `c`
differences `b j - b j₀` (of which `c - 1` are genuinely recyclable
directions, the `j₀`-th being zero) are carried by one integral
family. Layer: integral source lattice, no division. -/
theorem recyclable_directions_packet
    (red : A →+ B) (r : B →+ F) (delta : B →+ T)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    {c : ℕ} (b : Fin c → B) (t : T) (hcharge : ∀ j, delta (b j) = t)
    (j₀ : Fin c) :
    ∃ a : Fin c → A, ∀ j, r (red (a j)) = r (b j - b j₀) := by
  choose a ha using fun j =>
    differences_have_integral_reads red r delta hzero hexact b t hcharge j j₀
  exact ⟨a,ha⟩

end CommonSupport

section IndexComparison

variable {A B F T : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup F] [AddCommGroup T]

/-- DEFECT 2, scaling law (the `GSTOwnerBottSupportLanding.lean:36`
pattern at the common support): the integral read of an integrally
scaled source scales by the same integer. Layer: integral source
lattice and additive read; no `ℚ`-structure. -/
theorem read_scales (red : A →+ B) (r : B →+ F) (m : ℤ) (a : A) :
    r (red (m • a)) = m • r (red a) := by
  rw [map_zsmul,map_zsmul]

/-- DEFECT 2, integral side: integral `ell`-multiplication on a source
lattice need NOT be surjective — on `ℤ`, doubling misses every odd
integer (here `1`). The index obstruction `¬ Function.Surjective
(ell • ·)` is therefore a genuinely integral-lattice phenomenon.
Layer: `ℤ` as the integral source lattice, `•` is multiplication. -/
theorem two_smul_not_surjective :
    ¬ Function.Surjective (fun a : ℤ => (2 : ℤ) * a) := by
  intro h
  obtain ⟨x,hx⟩ := h 1
  have hx' : (2 : ℤ) * x = 1 := hx
  omega

/-- DEFECT 2, rational OUTPUT side (contrast only): after tensoring
with `ℚ` the same multiplication is surjective, because `2` becomes
invertible. This is exactly why the index defect must be measured on
the integral lattice: the rational read cannot see it. Layer: `ℚ`
appears only on the output side, never on the support. -/
theorem two_mul_surjective_rat :
    Function.Surjective (fun q : ℚ => (2 : ℚ) * q) := by
  intro y
  refine ⟨y / 2, ?_⟩
  field_simp

/-- DEFECT 2 at the common support, honest comparison: a denominator
`k : ℤ` that is a unit mod `ell` is invisible to the mod-`ell` read.
If `r (red a) = k • x` and `u` is an inverse of `k` modulo `ell`, the
denominator is absorbed into the integral source `a' := u • a`, since
`u * k ≡ 1 (ZMOD ell)` and `ell • x = 0` on the finite-coefficient
layer. Layer: integral source `A`, finite-coefficient read `F` with
`ell`-torsion; the proof only uses `map_zsmul`, `mul_smul` and the
torsion. -/
theorem denominator_invisible_mod_ell
    (red : A →+ B) (r : B →+ F) (ell u k : ℤ)
    (hcong : ell ∣ u * k - 1)
    (htorsion : ∀ x : F, ell • x = 0)
    (x : F) (a : A) (h : r (red a) = k • x) :
    ∃ a' : A, r (red a') = x := by
  refine ⟨u • a, ?_⟩
  have hscale : r (red ((u : ℤ) • a)) = (u : ℤ) • r (red a) :=
    read_scales red r u a
  have huk : (u * k) • x = x := by
    obtain ⟨m,hm⟩ := hcong
    have hz : (u * k - 1) • x = 0 := by
      rw [hm,mul_smul]
      exact htorsion (m • x)
    have hsplit : u * k = (u * k - 1) + 1 := by omega
    rw [hsplit,add_smul,hz,zero_add,one_smul]
  rw [hscale,h,← mul_smul,huk]

/-- ZMod packaging of `denominator_invisible_mod_ell`: the hypothesis
`IsUnit (k : ZMod ell)` is exactly the invertibility of the
denominator on the finite-coefficient layer, and it is absorbed into
an integral source. Layer: finite coefficients `ZMod ell` on the read
hypothesis, integral source `A` on the conclusion. -/
theorem denominator_invisible_zmod
    (red : A →+ B) (r : B →+ F)
    {ell : ℕ} (k : ℤ) (hk : IsUnit (k : ZMod ell))
    (htorsion : ∀ x : F, (ell : ℤ) • x = 0)
    (x : F) (a : A) (h : r (red a) = (k : ℤ) • x) :
    ∃ a' : A, r (red a') = x := by
  obtain ⟨u,hu⟩ := ZMod.intCast_surjective (((k : ℤ) : ZMod ell)⁻¹)
  have hu' : ((u : ℤ) : ZMod ell) = ((k : ℤ) : ZMod ell)⁻¹ := hu
  have huk : ((u * k : ℤ) : ZMod ell) = 1 := by
    rw [Int.cast_mul,hu',ZMod.inv_mul_of_unit _ hk]
  have h0 : ((u * k - 1 : ℤ) : ZMod ell) = 0 := by
    rw [Int.cast_sub,Int.cast_one,huk,sub_self]
  exact denominator_invisible_mod_ell red r (ell : ℤ) u k
    ((ZMod.intCast_zmod_eq_zero_iff_dvd (u * k - 1) ell).mp h0) htorsion x a h

end IndexComparison

#check @integral_read_iff_charge_recycled
#check @packet_of_charge_kernel
#check @packet_of_charge_kernel_family
#check @differences_have_integral_reads
#check @recyclable_directions_packet
#check @read_scales
#check @two_smul_not_surjective
#check @two_mul_surjective_rat
#check @denominator_invisible_mod_ell
#check @denominator_invisible_zmod

#print axioms integral_read_iff_charge_recycled
#print axioms packet_of_charge_kernel
#print axioms packet_of_charge_kernel_family
#print axioms differences_have_integral_reads
#print axioms recyclable_directions_packet
#print axioms read_scales
#print axioms two_smul_not_surjective
#print axioms two_mul_surjective_rat
#print axioms denominator_invisible_mod_ell
#print axioms denominator_invisible_zmod

end GSTCommonSupportPacket
