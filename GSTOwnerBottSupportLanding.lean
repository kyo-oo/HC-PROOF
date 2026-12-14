import GSTOwnerCompressedPrimitiveChamber
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# GST finite-coefficient native source and support landing

One genuinely geometric higher Chow lift, one Bott degree above the
ordinary root (or one step below the comparison level at a first
obstruction), can land through its actual projection support. The
geometric proof is in owner-bott-support/proof.md.

The algebra below implements torsion-budget cancellation, fixed
integralized Hodge projection, and the owner's prime native batch.
The support cohomology and motivic comparison are separate geometric
inputs. In particular no inverse Bott operation is postulated.
-/

noncomputable section
open scoped BigOperators Matrix
namespace GSTOwnerBottSupportLanding

section TorsionLift

variable {A B T H M : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup T]
  [AddCommGroup H] [AddCommGroup M]

/-- Coefficient Bockstein exactness: kill only the torsion of the
specific modular support witness, not that of the whole variety. -/
theorem lift_after_torsion_kill (red : A →+ B) (delta : B →+ T)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (z : B) (d : ℤ) (hk : d • delta z = 0) :
    ∃ a : A, red a = d • z := by
  apply hexact
  rw [map_zsmul, hk]

/-- For the ordinary integral Betti lattice, coefficient exactness
turns a scaled modular read into an actual integral carry equation. -/
theorem carry_of_scaled_reduction (red : H →+ M) (q d : ℤ)
    (hker : ∀ w, red w = 0 → ∃ e : H, w = q • e)
    (x y : H) (h : red y = d • red x) :
    ∃ e : H, y = d • x + q • e := by
  have hz : red (y - d • x) = 0 := by rw [map_sub, map_zsmul, h, sub_self]
  obtain ⟨e,he⟩ := hker _ hz
  refine ⟨e, ?_⟩
  rw [← he, add_comm, sub_add_cancel]

/-- Compose the two exact sequences. A nonzero torsion budget is
allowed; cohomology on the support need not be torsion-free. -/
theorem integral_support_carry
    (redS : A →+ B) (delta : B →+ T)
    (f : A →+ H) (fm : B →+ M) (red : H →+ M)
    (hsq : ∀ a, red (f a) = fm (redS a))
    (hexact : ∀ b, delta b = 0 → ∃ a, redS a = b)
    (q d : ℤ) (hker : ∀ w, red w = 0 → ∃ e : H, w = q • e)
    (x : H) (z : B) (hz : fm z = red x) (hk : d • delta z = 0) :
    ∃ a : A, ∃ e : H, f a = d • x + q • e := by
  obtain ⟨a,ha⟩ := lift_after_torsion_kill redS delta hexact z d hk
  have hh : red (f a) = d • red x := by rw [hsq, ha, map_zsmul, hz]
  obtain ⟨e,he⟩ := carry_of_scaled_reduction red q d hker x (f a) hh
  exact ⟨a,e,he⟩

end TorsionLift

section Batch

variable {A : Type*} [AddCommGroup A] [Module ℚ A]

/-- Each native column may have a different known nonzero rational
scale. Even losing many radix digits does not harm the batch if one
unit terminal digit of the scaled columns survives. -/
theorem source_of_scaled_triangular_reads
    (ell c : ℕ) [Fact ell.Prime]
    (cl : A →ₗ[ℚ] (Fin c → ℚ)) (Z : Fin c → A)
    (scale : Fin c → ℚ) (hscale : ∀ j, scale j ≠ 0)
    (M : Matrix (Fin c) (Fin c) ℤ) (d : ℤ)
    (hd : (d : ZMod ell) ≠ 0)
    (hcl : ∀ i j, cl (Z j) i = scale j * (M i j : ℚ))
    (hdiag : ∀ i, (M i i : ZMod ell) = (d : ZMod ell))
    (htri : ∀ i j, j < i → (M i j : ZMod ell) = 0) :
    Function.Surjective cl := by
  let k : ℤ := ((d : ZMod ell)⁻¹).val
  have hk : (k : ZMod ell) = (d : ZMod ell)⁻¹ := by
    simp [k]
  let M' : Matrix (Fin c) (Fin c) ℤ := fun i j => k * M i j
  apply GSTOwnerPrimeNativeBatch.source_of_modular_triangular_reads ell c cl
    (fun j => ((k : ℚ) / scale j) • Z j) M'
  · intro i j
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, hcl, M', Int.cast_mul]
    field_simp [hscale j]
  · intro i
    change ((k * M i i : ℤ) : ZMod ell) = 1
    rw [Int.cast_mul,hk,hdiag,inv_mul_cancel₀ hd]
  · intro i j hij
    change ((k * M i j : ℤ) : ZMod ell) = 0
    rw [Int.cast_mul,htri i j hij,mul_zero]

/-- One truncated prime-power batch suffices even after a separate
torsion budget for every column, provided there is one digit left.
The integralized Hodge projection may contribute a common
prime-unit multiplier d to the terminal triangle. -/
theorem source_of_prime_power_budget
    (ell c : ℕ) [Fact ell.Prime]
    (cl : A →ₗ[ℚ] (Fin c → ℚ)) (Z : Fin c → A)
    (t ν : Fin c → ℕ) (hlt : ∀ j, t j < ν j)
    (d : ℤ) (hd : (d : ZMod ell) ≠ 0)
    (R E : Matrix (Fin c) (Fin c) ℤ)
    (hdiag : ∀ i, (R i i : ZMod ell) = 1)
    (htri : ∀ i j, j < i → (R i j : ZMod ell) = 0)
    (hcl : ∀ i j, cl (Z j) i =
      (((ell : ℤ) ^ t j * d * R i j + (ell : ℤ) ^ ν j * E i j : ℤ) : ℚ)) :
    Function.Surjective cl := by
  let M : Matrix (Fin c) (Fin c) ℤ :=
    fun i j => d * R i j + (ell : ℤ) ^ (ν j - t j) * E i j
  have hp : (ell : ℚ) ≠ 0 := by
    exact_mod_cast (Fact.out : Nat.Prime ell).ne_zero
  have hm : ∀ i j, (M i j : ZMod ell) = (d : ZMod ell) * (R i j : ZMod ell) := by
    intro i j
    change ((d * R i j + (ell : ℤ) ^ (ν j - t j) * E i j : ℤ) : ZMod ell) = _
    have hpos : ν j - t j ≠ 0 := by have hh := hlt j; omega
    simp [hpos]
  apply source_of_scaled_triangular_reads ell c cl Z
    (fun j => (ell : ℚ)^t j) (fun j => pow_ne_zero _ hp) M d hd
  · intro i j
    rw [hcl]
    have heq : t j + (ν j - t j) = ν j := by have hh := hlt j; omega
    change (((ell : ℤ) ^ t j * d * R i j + (ell : ℤ) ^ ν j * E i j : ℤ) : ℚ) =
      (ell : ℚ)^t j * ((d * R i j + (ell : ℤ) ^ (ν j - t j) * E i j : ℤ) : ℚ)
    push_cast
    rw [mul_add, ← mul_assoc ((ell : ℚ)^t j) ((ell : ℚ)^(ν j-t j)), ← pow_add, heq]
    ring
  · intro i
    rw [hm,hdiag,mul_one]
  · intro i j hij
    rw [hm,htri i j hij,mul_zero]

/-- Integrally clear ONE Hodge projection, independent of all
supports. Project each actual integral support carry; only the
prime-adic cost of the fixed projection is added to the
individual Bockstein torsion budget. -/
theorem source_of_projected_support_batch
    {H : Type*} [AddCommGroup H]
    (ell c v : ℕ) [Fact ell.Prime]
    (cl : A →ₗ[ℚ] (Fin c → ℚ)) (P : H →+ (Fin c → ℤ))
    (Z : Fin c → A) (x b e : Fin c → H)
    (t ν : Fin c → ℕ) (hbudget : ∀ j, t j + v < ν j)
    (d : ℤ) (hd : (d : ZMod ell) ≠ 0)
    (R : Matrix (Fin c) (Fin c) ℤ)
    (hdiag : ∀ i, (R i i : ZMod ell) = 1)
    (htri : ∀ i j, j < i → (R i j : ZMod ell) = 0)
    (hcarry : ∀ j, b j = ((ell : ℤ)^t j) • x j + ((ell : ℤ)^ν j) • e j)
    (hproj : ∀ i j, P (x j) i = (ell : ℤ)^v * d * R i j)
    (hZ : ∀ i j, cl (Z j) i = (P (b j) i : ℚ)) :
    Function.Surjective cl := by
  apply source_of_prime_power_budget ell c cl Z
    (fun j => t j + v) ν hbudget d hd R (fun i j => P (e j) i) hdiag htri
  intro i j
  rw [hZ, hcarry, map_add, map_zsmul, map_zsmul]
  change (((ell : ℤ)^t j * P (x j) i + (ell : ℤ)^ν j * P (e j) i : ℤ) : ℚ) = _
  rw [hproj, pow_add]
  push_cast
  ring

/-- If the projected support batch does not span, at least one
terminal torsion/denominator budget exhausts its modulus.
There is no common-support or uniform coefficient premise. -/
theorem nonspanning_forces_budget_exhaustion
    {H : Type*} [AddCommGroup H]
    (ell c v : ℕ) [Fact ell.Prime]
    (cl : A →ₗ[ℚ] (Fin c → ℚ)) (P : H →+ (Fin c → ℤ))
    (Z : Fin c → A) (x b e : Fin c → H)
    (t ν : Fin c → ℕ)
    (d : ℤ) (hd : (d : ZMod ell) ≠ 0)
    (R : Matrix (Fin c) (Fin c) ℤ)
    (hdiag : ∀ i, (R i i : ZMod ell) = 1)
    (htri : ∀ i j, j < i → (R i j : ZMod ell) = 0)
    (hcarry : ∀ j, b j = ((ell : ℤ)^t j) • x j + ((ell : ℤ)^ν j) • e j)
    (hproj : ∀ i j, P (x j) i = (ell : ℤ)^v * d * R i j)
    (hZ : ∀ i j, cl (Z j) i = (P (b j) i : ℚ))
    (hbad : ¬Function.Surjective cl) :
    ∃ j, ν j ≤ t j + v := by
  by_contra! h
  exact hbad (source_of_projected_support_batch ell c v cl P Z x b e t ν
    h d hd R hdiag htri hcarry hproj hZ)

/-- Covers and moving supports may contribute different prime-unit factors.
No simultaneous choice of a common unit or common carrier is necessary. -/
theorem source_of_variable_unit_reads
    (ell c : ℕ) [Fact ell.Prime]
    (cl : A →ₗ[ℚ] (Fin c → ℚ)) (Z : Fin c → A)
    (scale : Fin c → ℚ) (hscale : ∀ j, scale j ≠ 0)
    (M : Matrix (Fin c) (Fin c) ℤ)
    (d : Fin c → ℤ) (hd : ∀ j, (d j : ZMod ell) ≠ 0)
    (hcl : ∀ i j, cl (Z j) i = scale j * (M i j : ℚ))
    (hdiag : ∀ j, (M j j : ZMod ell) = (d j : ZMod ell))
    (htri : ∀ i j, j < i → (M i j : ZMod ell) = 0) :
    Function.Surjective cl := by
  let k : Fin c → ℤ := fun j => ((d j : ZMod ell)⁻¹).val
  have hk : ∀ j, (k j : ZMod ell) = (d j : ZMod ell)⁻¹ := by
    intro j
    simp [k]
  let M' : Matrix (Fin c) (Fin c) ℤ := fun i j => k j * M i j
  apply GSTOwnerPrimeNativeBatch.source_of_modular_triangular_reads ell c cl
    (fun j => ((k j : ℚ) / scale j) • Z j) M'
  · intro i j
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, hcl, M', Int.cast_mul]
    field_simp [hscale j]
  · intro j
    change ((k j * M j j : ℤ) : ZMod ell) = 1
    rw [Int.cast_mul, hk, hdiag, inv_mul_cancel₀ (hd j)]
  · intro i j hij
    change ((k j * M i j : ℤ) : ZMod ell) = 0
    rw [Int.cast_mul, htri i j hij, mul_zero]

/-- An independently landed subpacket already supplies every read on
its selected addresses. Other columns may be entirely unavailable. -/
theorem selected_terminal_source
    (ell c k : ℕ) [Fact ell.Prime]
    (cl : A →ₗ[ℚ] (Fin c → ℚ)) (e : Fin k ↪o Fin c)
    (Z : Fin k → A) (M : Matrix (Fin k) (Fin k) ℤ)
    (hcl : ∀ i j, cl (Z j) (e i) = (M i j : ℚ))
    (hdiag : ∀ j, (M j j : ZMod ell) = 1)
    (htri : ∀ i j, j < i → (M i j : ZMod ell) = 0) :
    ∀ x : Fin k → ℚ, ∃ z : A, ∀ i, cl z (e i) = x i := by
  let pr : (Fin c → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
    { toFun := fun f i => f (e i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hs := GSTOwnerPrimeNativeBatch.source_of_modular_triangular_reads
    ell k (pr.comp cl) Z M hcl hdiag htri
  intro x
  obtain ⟨z,hz⟩ := hs x
  exact ⟨z,fun i => congrFun hz i⟩

end Batch

section HigherNativeBatch

open GSTOwnerPrimeJetCollision
variable {R A V B : Type*} [CommRing R]
  [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V]
  [AddCommGroup B] [Module R B]

/-- The high positive-jet packet is balanced over ANY coefficient
ring, in particular ZMod (ell^nu) which need not be a field. -/
theorem highJets_charge_zero (n c : ℕ) (hc : c ≤ n) (a : Fin c → A) :
    ∑ i, highJets (R := R) n c a i = 0 := by
  simp only [highJets_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  have hk : n-k.val = (n-k.val-1)+1 := by omega
  rw [hk]
  exact positive_jet_charge_zero n (n-k.val-1) (a k)

/-- Only selected terminal addresses are needed to decode the
upper triangular jet packet. The proof has no division at all. -/
theorem highJets_terminal_zero (n c : ℕ) (hc : c ≤ n+1)
    (a : Fin c → V)
    (h : ∀ j : Fin c, highJets (R := R) n c a ⟨n-j.val,by omega⟩ = 0) :
    ∀ j, a j = 0 := by
  intro i
  induction i using Fin.strong_induction_on with
  | h i ih =>
    have hi := h i
    rw [highJets_apply, Finset.sum_eq_single i] at hi
    · rwa [jet_unit_receipt] at hi
    · intro k _ hki
      by_cases hk : k < i
      · rw [ih k hk, map_zero, Pi.zero_apply]
      · apply jet_zero_above
        change n-k.val < n-i.val
        have hh : i < k := lt_of_le_of_ne (le_of_not_gt hk) (Ne.symm hki)
        have hh' : i.val < k.val := hh
        omega
    · simp

/-- A stage may be finite coefficient, very high Chow degree,
or ordinary Chow. The actual boundary need only realize the
terminal positions of one jet batch. Full surjectivity of the
logarithmic regulator is not requested. -/
theorem terminal_batch_iff_root_lifts
    (n c : ℕ) (hc : c ≤ n)
    (cl : A →ₗ[R] V) (boundary : B →ₗ[R] (Fin (n+1) → A))
    (hbalanced : ∀ a : Fin (n+1) → A, (∑ i, a i) = 0 → ∃ z, boundary z = a)
    (x : Fin c → V) :
    (∃ z : B, ∀ j : Fin c,
      cl (boundary z ⟨n-j.val,by omega⟩) =
        highJets (R := R) n c x ⟨n-j.val,by omega⟩) ↔
      ∀ j, x j ∈ LinearMap.range cl := by
  constructor
  · rintro ⟨z,hz⟩
    let Q := (LinearMap.range cl).mkQ
    have hzero : ∀ j : Fin c,
        highJets (R := R) n c (fun j => Q (x j)) ⟨n-j.val,by omega⟩ = 0 := by
      intro j
      rw [← highJets_natural Q n c x]
      change Q (highJets (R := R) n c x ⟨n-j.val,by omega⟩) = 0
      rw [← hz]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
    intro j
    exact (Submodule.Quotient.mk_eq_zero _).mp
      (highJets_terminal_zero n c (by omega) _ hzero j)
  · intro h
    choose a ha using h
    obtain ⟨z,hz⟩ := hbalanced (highJets (R := R) n c a)
      (highJets_charge_zero n c hc a)
    refine ⟨z,?_⟩
    intro j
    rw [hz]
    have hn := highJets_natural cl n c a
    rw [show (fun j => cl (a j)) = x from funext ha] at hn
    exact congrFun hn ⟨n-j.val,by omega⟩

/-- Genuine comparison-grade source birth: the actual root
comparison and balanced localization section produce an actual
higher native source with ALL high-jet receipts. -/
theorem high_native_batch_of_comparison
    (n c : ℕ) (hc : c ≤ n)
    (cl : A →ₗ[R] V) (boundary : B →ₗ[R] (Fin (n+1) → A))
    (hcomparison : Function.Surjective cl)
    (hbalanced : ∀ a : Fin (n+1) → A, (∑ i, a i) = 0 → ∃ z, boundary z = a)
    (x : Fin c → V) :
    ∃ z : B, ∀ i, cl (boundary z i) = highJets (R := R) n c x i := by
  choose a ha using fun j => hcomparison (x j)
  obtain ⟨z,hz⟩ := hbalanced (highJets (R := R) n c a)
    (highJets_charge_zero n c hc a)
  refine ⟨z,?_⟩
  intro i
  rw [hz]
  have hn := highJets_natural cl n c a
  rw [show (fun j => cl (a j)) = x from funext ha] at hn
  exact congrFun hn i

end HigherNativeBatch

section TraceCost

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Exact restriction/corestriction cost: an extension that kills
a full-order modular generic class spends all its digits. -/
theorem trace_degree_dvd_of_full_order
    (res : A →+ B) (cor : B →+ A) (N m : ℕ)
    (htrace : ∀ a, cor (res a) = N • a)
    (x : A) (horder : ∀ k : ℕ, k • x = 0 → m ∣ k)
    (hk : res x = 0) :
    m ∣ N := by
  apply horder
  rw [← htrace, hk, map_zero]

theorem no_full_order_cover_budget
    (ell ν s d : ℕ) (hp : Nat.Prime ell) (hd : ¬ell ∣ d)
    (res : A →+ B) (cor : B →+ A)
    (htrace : ∀ a, cor (res a) = (ell^s*d) • a)
    (x : A) (horder : ∀ k : ℕ, k • x = 0 → ell^ν ∣ k)
    (hk : res x = 0) :
    ν ≤ s := by
  have h := trace_degree_dvd_of_full_order res cor (ell^s*d) (ell^ν) htrace x horder hk
  by_contra! hv
  have h' : ell^(s+1) ∣ ell^s*d := (pow_dvd_pow ell (by omega)).trans h
  rw [pow_succ] at h'
  exact hd (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp.pos) h')

end TraceCost

section TorsionExtension

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- A support extension incurs at most the sum of the two
prime-power budgets (smooth torsion and vanishing lattice cost).
The class need not have a split extension. -/
theorem torsion_budget_of_extension (ell a b : ℕ)
    (incl : A →+ B) (quot : B →+ C)
    (hexact : ∀ y, quot y = 0 → ∃ x, incl x = y)
    (y : B) (hquot : (ell^b) • quot y = 0)
    (hsub : ∀ x, incl x = (ell^b) • y → (ell^a) • incl x = 0) :
    (ell^(a+b)) • y = 0 := by
  have hz : quot ((ell^b) • y) = 0 := by rw [map_nsmul,hquot]
  obtain ⟨x,hx⟩ := hexact _ hz
  have hh := hsub x hx
  rw [hx, smul_smul, ← pow_add] at hh
  exact hh

end TorsionExtension

section GenericHeight

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- If all finite coefficient reads have integral symbol lifts, the
coefficient exact sequence has no torsion in the next integral degree. -/
theorem coefficient_symbol_lifts_kill_torsion
    (m : ℕ) (red : A →+ B) (delta : B →+ C)
    (hsurj : Function.Surjective red) (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ c, m • c = 0 → ∃ b, delta b = c) :
    ∀ c : C, m • c = 0 → c = 0 := by
  intro c hc
  obtain ⟨b,hb⟩ := hexact c hc
  obtain ⟨a,ha⟩ := hsurj b
  rw [← hb, ← ha, hzero]

/-- In torsion-free generic integral cohomology, the precise order of
a prime-power read is controlled by integral divisibility, not by
the choice of a higher motivic representative. -/
theorem pow_reduction_zero_iff_division [IsAddTorsionFree A]
    (ell ν k : ℕ) (hne : ell ≠ 0) (hk : k ≤ ν)
    (red : A →+ B) (hker : ∀ x, red x = 0 ↔ ∃ y, x = (ell^ν) • y)
    (x : A) : (ell^k) • red x = 0 ↔ ∃ y : A, x = (ell^(ν-k)) • y := by
  have hsum : k + (ν-k) = ν := by omega
  rw [← map_nsmul, hker]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y,?_⟩
    apply IsAddTorsionFree.nsmul_right_injective (pow_ne_zero k hne)
    change (ell^k) • x = (ell^k) • ((ell^(ν-k)) • y)
    rw [hy, smul_smul, ← pow_add, hsum]
  · rintro ⟨y,hy⟩
    refine ⟨y,?_⟩
    rw [hy, smul_smul, ← pow_add, hsum]

theorem prime_indivisible_no_short_power [IsAddTorsionFree A]
    (ell ν k : ℕ) (hne : ell ≠ 0) (hk : k < ν)
    (red : A →+ B) (hker : ∀ x, red x = 0 ↔ ∃ y, x = (ell^ν) • y)
    (x : A) (hind : ¬∃ y : A, x = ell • y) :
    (ell^k) • red x ≠ 0 := by
  intro hz
  obtain ⟨y,hy⟩ := (pow_reduction_zero_iff_division ell ν k hne (by omega) red hker x).mp hz
  apply hind
  refine ⟨(ell^(ν-k-1)) • y,?_⟩
  rw [smul_smul, ← pow_succ', show ν-k-1+1 = ν-k by omega, ← hy]

end GenericHeight

section ChargeRecycling

variable {K A B F T : Type*} [Field K] [AddCommGroup A]
  [AddCommGroup B] [Module K B] [AddCommGroup F] [Module K F]
  [AddCommGroup T] [Module K T]

/-- A zero-target support witness can cancel a nonzero Bockstein
charge. This is the exact owner collision/recycling rule for actual
coefficient support sequences, not a new ordinary source axiom. -/
theorem integral_read_iff_charge_recycled
    (red : A →+ B) (r : B →ₗ[K] F) (delta : B →ₗ[K] T)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (b : B) :
    (∃ a, r (red a) = r b) ↔ ∃ w : B, r w = 0 ∧ delta w = delta b := by
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨b-red a,?_,?_⟩
    · rw [map_sub,ha,sub_self]
    · rw [map_sub,hzero,sub_zero]
  · rintro ⟨w,hw,hd⟩
    obtain ⟨a,ha⟩ := hexact (b-w) (by rw [map_sub,hd,sub_self])
    exact ⟨a,by rw [ha,map_sub,hw,sub_zero]⟩

/-- A common support carrying many modular root letters already
has a recyclable integral packet on the kernel of its charge map,
whether or not any of the chosen letters is individually uncharged. -/
theorem charge_kernel_has_integral_reads
    (red : A →+ B) (r : B →ₗ[K] F) (delta : B →ₗ[K] T)
    (s : F →ₗ[K] B) (hsection : ∀ x, r (s x) = x)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b) :
    ∀ x ∈ (delta.comp s).ker, ∃ a, r (red a) = x := by
  intro x hx
  obtain ⟨a,ha⟩ := hexact (s x) (LinearMap.mem_ker.mp hx)
  exact ⟨a,by rw [ha,hsection]⟩

/-- Cardinal rank gain after simultaneous charge recycling. The
rank cost is the dimension of the charge range, not the number
of nonzero charges or the sum of their individual orders. -/
theorem charge_kernel_rank [FiniteDimensional K F] [FiniteDimensional K T]
    (delta : F →ₗ[K] T) :
    Module.finrank K F - Module.finrank K T ≤
      Module.finrank K delta.ker := by
  have h := delta.finrank_range_add_finrank_ker
  have h' := Submodule.finrank_le delta.range
  omega

/-- Full charge recycling is equivalent to integral read surjectivity
when the modular readings are surjective. No choice of a section
of the Bockstein map is assumed. -/
theorem full_integral_read_iff_recycling
    (red : A →+ B) (r : B →ₗ[K] F) (delta : B →ₗ[K] T)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (hr : Function.Surjective r) :
    Function.Surjective (fun a => r (red a)) ↔
      ∀ b : B, ∃ w : B, r w = 0 ∧ delta w = delta b := by
  constructor
  · intro h b
    exact (integral_read_iff_charge_recycled red r delta hzero hexact b).mp (h (r b))
  · intro h x
    obtain ⟨b,hb⟩ := hr x
    obtain ⟨a,ha⟩ := (integral_read_iff_charge_recycled red r delta hzero hexact b).mpr (h b)
    exact ⟨a,ha.trans hb⟩

/-- The exact canonical obstruction is the charge modulo all
zero-read charges. The kernel equals the complete uncharged
read subspace, for any chosen modular section. -/
theorem canonical_charge_kernel
    (r : B →ₗ[K] F) (delta : B →ₗ[K] T) (s : F →ₗ[K] B)
    (hs : ∀ x, r (s x) = x) :
    let D := Submodule.map delta r.ker
    let omega := D.mkQ.comp (delta.comp s)
    omega.ker = Submodule.map r delta.ker := by
  dsimp only
  ext x
  constructor
  · intro hx
    have hzero := LinearMap.mem_ker.mp hx
    change (Submodule.map delta r.ker).mkQ (delta (s x)) = 0 at hzero
    obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp
      ((Submodule.Quotient.mk_eq_zero _).mp hzero)
    refine Submodule.mem_map.mpr ⟨s x - w,?_,?_⟩
    · rw [LinearMap.mem_ker,map_sub,he,sub_self]
    · rw [map_sub,hs,LinearMap.mem_ker.mp hw,sub_zero]
  · intro hx
    obtain ⟨z,hz,he⟩ := Submodule.mem_map.mp hx
    apply LinearMap.mem_ker.mpr
    change (Submodule.map delta r.ker).mkQ (delta (s x)) = 0
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine Submodule.mem_map.mpr ⟨s x-z,?_,?_⟩
    · rw [LinearMap.mem_ker,map_sub,hs,he,sub_self]
    · rw [map_sub,LinearMap.mem_ker.mp hz,sub_zero]

/-- Exact loss formula, counting only irrecyclable charges. -/
theorem canonical_charge_rank [FiniteDimensional K F]
    (r : B →ₗ[K] F) (delta : B →ₗ[K] T) (s : F →ₗ[K] B)
    (hs : ∀ x, r (s x) = x) :
    let omega := (Submodule.map delta r.ker).mkQ.comp (delta.comp s)
    Module.finrank K (Submodule.map r delta.ker) +
      Module.finrank K omega.range = Module.finrank K F := by
  dsimp only
  have hh := ((Submodule.map delta r.ker).mkQ.comp (delta.comp s)).finrank_range_add_finrank_ker
  rw [canonical_charge_kernel r delta s hs] at hh
  omega

end ChargeRecycling

section Saturation

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- For an integral target whose restriction is divisible modulo m,
the residual free-lattice saturation defect is exactly the failure
of the divider to return from the original compact geometry up to
m-torsion. This comparison does not assert saturation. -/
theorem supported_carry_iff_divider_recycles
    (r : A →+ B) (m : ℕ) (x : A) (c : B)
    (hr : r x = m • c) :
    (∃ e : A, r (x - m • e) = 0) ↔ ∃ e : A, m • (c - r e) = 0 := by
  simp only [map_sub,map_nsmul,hr,nsmul_sub]

end Saturation

#print axioms canonical_charge_kernel
#print axioms canonical_charge_rank
#print axioms integral_read_iff_charge_recycled
#print axioms charge_kernel_has_integral_reads
#print axioms charge_kernel_rank
#print axioms full_integral_read_iff_recycling
#print axioms supported_carry_iff_divider_recycles
#print axioms source_of_variable_unit_reads
#print axioms selected_terminal_source
#print axioms coefficient_symbol_lifts_kill_torsion
#print axioms pow_reduction_zero_iff_division
#print axioms prime_indivisible_no_short_power
#print axioms torsion_budget_of_extension
#print axioms lift_after_torsion_kill
#print axioms integral_support_carry
#print axioms highJets_charge_zero
#print axioms highJets_terminal_zero
#print axioms terminal_batch_iff_root_lifts
#print axioms high_native_batch_of_comparison
#print axioms source_of_scaled_triangular_reads
#print axioms source_of_prime_power_budget
#print axioms source_of_projected_support_batch
#print axioms nonspanning_forces_budget_exhaustion
#print axioms trace_degree_dvd_of_full_order
#print axioms no_full_order_cover_budget

end GSTOwnerBottSupportLanding
