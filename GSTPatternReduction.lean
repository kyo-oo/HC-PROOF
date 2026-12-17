import GSTOwnerPrimeJetCollision
import GSTOwnerPrimeNativeBatch
import GSTOwnerBottSupportLanding

/-!
# GST pattern reduction (Theorem C)

## The three-layer ledger of the ED/ML leaf

The surjectivity deposit demanded by the I-MODTATE gate decomposes into three
layers of completely different status.

1. **Deposit surjectivity - unconditional in the owner's geometry.**  Given
   native letters `Z : Fin c → A` whose integral read matrix reduces mod `ell`
   to a unit-triangular matrix, the read map `cl` is surjective. This is the
   corpus theorem `GSTOwnerPrimeNativeBatch.source_of_modular_triangular_reads`
   and its jet-batch form `universal_source_of_one_modular_jet_batch`. It is
   invoked below, never reproved.

2. **Jet triangularization - unconditional in the corpus.** The high-jet table
   of the unit packet, read at the receipt addresses, is unit-upper-triangular
   over every field (`GSTOwnerPrimeNativeBatch.batch_diagonal`,
   `batch_zero_below`). Consequently every family `(R, D)` carrying the
   handoff pattern delivers *triangular* letters
   (`pattern_imp_triangular_letters`). The triangular-to-identity upgrade of
   the receipt matrix is the unipotent normalization step of
   `GSTOwnerBottSupportLanding.source_of_scaled_triangular_reads` (lines
   83-96), packaged in the sibling module `GSTIntegralLatticeIndex`; it is not
   needed for surjectivity, which consumes triangular letters directly.

3. **Mod-ell unit-letter realization - the exact remaining I-MODTATE
   content.** `unit_letters_imp_pattern_reads` shows that unit letters
   *generate* the handoff certificate: the family `R i := highJets n c Z i` is
   balanced (`highJets_charge_zero`), reads naturally (`highJets_natural`),
   and its integer jet table `D` casts mod `ell` onto the unit packet's
   high-jet table, i.e. the exact `HandoffCertificate` pattern.
   `surjective_of_unit_letters` chains this with layer 1. The gate therefore
   reduces to producing the unit letters themselves; nothing else remains.

## Honesty note on the converse

The receipt extraction only sees the diagonal and below-diagonal laws, so the
honest converse is triangular, not identity: the unit packet's high-jet table
has nonzero jet entries above the diagonal, and the pattern does not force the
corresponding shadows in `D` to vanish. `pattern_imp_unit_letters` records the
exact extra hypothesis (vanishing of the above-diagonal receipt shadows) under
which the identity form is recovered.
-/

noncomputable section
namespace GSTPatternReduction

open GSTOwnerPrimeJetCollision
open scoped BigOperators

section Cast

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The value coordinate of a vector-valued jet is read entrywise. This is
`jet_natural` for the coordinate projection `LinearMap.proj j`. -/
theorem jet_entrywise (n m c : ℕ) (v : Fin c → R) (i : Fin (n+1)) (j : Fin c) :
    (jet (R := R) n m v i) j = jet (R := R) n m (v j) i :=
  congrFun (jet_natural (LinearMap.proj j : (Fin c → R) →ₗ[R] R) n m v) i

/-- Jets of scalars commute with coefficient-ring casts. The jet is built
from the cyclic shift and subtraction only, so its coefficients are integers
and survive every reduction of characteristic. -/
theorem jet_cast (f : R →+* S) (n m : ℕ) (x : R) (i : Fin (n+1)) :
    f (jet (R := R) n m x i) = jet (R := S) n m (f x) i := by
  induction m generalizing i with
  | zero =>
    by_cases hi : i = 0
    · subst hi
      simp [jet, headPacket]
    · simp [jet, headPacket, Pi.single_eq_of_ne hi, map_zero]
  | succ m ih =>
    rw [jet_succ, jet_succ, delta_apply, delta_apply, map_sub,
      ih ((finRotate (n+1)).symm i), ih i]

/-- The integer jet table of a packet and the jet table of its cast agree
entrywise. -/
theorem highJets_cast (f : R →+* S) (n c : ℕ) (P : Fin c → Fin c → R)
    (i : Fin (n+1)) (j : Fin c) :
    f (highJets (R := R) n c P i j) =
      highJets (R := S) n c (fun k j' => f (P k j')) i j := by
  simp only [highJets_apply, Finset.sum_apply, jet_entrywise]
  rw [map_sum f]
  exact Finset.sum_congr rfl (fun k _ => jet_cast f n (n - k.val) (P k j) i)

end Cast

section Letters

/-- **Unit letters.** Native elements `Z j` whose integral read matrix `M`
(`cl (Z j) i = M i j`) reduces mod `ell` to the unit packet, i.e. to the
identity matrix. This is the strongest receipt form: the letters themselves
already realize the mod-`ell` identity. -/
def UnitLetters (A : Type*) [AddCommGroup A] [Module ℚ A] {c : ℕ}
    (cl : A →ₗ[ℚ] (Fin c → ℚ)) (ell : ℕ) [Fact ell.Prime] : Prop :=
  ∃ (Z : Fin c → A) (M : Fin c → Fin c → ℤ),
    (∀ i j, cl (Z j) i = (M i j : ℚ)) ∧
    (∀ i j, (M i j : ZMod ell) = GSTOwnerPrimeNativeBatch.unitPacket (ZMod ell) c i j)

/-- **Triangular letters.** Native elements whose integral read matrix is
unit-upper-triangular mod `ell` (unit diagonal, zero below the diagonal).
This is exactly what `GSTOwnerPrimeNativeBatch.source_of_modular_triangular_reads`
consumes, hence exactly what surjectivity needs. -/
def TriangularLetters (A : Type*) [AddCommGroup A] [Module ℚ A] {c : ℕ}
    (cl : A →ₗ[ℚ] (Fin c → ℚ)) (ell : ℕ) [Fact ell.Prime] : Prop :=
  ∃ (Z : Fin c → A) (M : Fin c → Fin c → ℤ),
    (∀ i j, cl (Z j) i = (M i j : ℚ)) ∧
    (∀ i, (M i i : ZMod ell) = 1) ∧
    (∀ i j, j < i → (M i j : ZMod ell) = 0)

/-- Identity letters are in particular triangular letters. -/
theorem triangular_letters_of_unit_letters {A : Type*} [AddCommGroup A] [Module ℚ A]
    {c : ℕ} (cl : A →ₗ[ℚ] (Fin c → ℚ)) (ell : ℕ) [Fact ell.Prime]
    (h : UnitLetters A cl ell) : TriangularLetters A cl ell := by
  obtain ⟨Z, M, hcl, hmod⟩ := h
  refine ⟨Z, M, hcl, ?_, ?_⟩
  · intro i
    rw [hmod i i]
    simp [GSTOwnerPrimeNativeBatch.unitPacket]
  · intro i j hij
    rw [hmod i j]
    simp only [GSTOwnerPrimeNativeBatch.unitPacket]
    exact Pi.single_eq_of_ne (ne_of_lt hij) (1 : ZMod ell)

/-- **Theorem C, forward direction.** Unit letters generate the handoff
certificate. The native family `R i := highJets n c Z i` is balanced, its
read is natural, and the integer jet table `D` of the letters is an integral
matrix whose mod-`ell` shadow is the unit packet's high-jet table - the exact
`HandoffCertificate` shape consumed by
`GSTOwnerPrimeNativeBatch.universal_source_of_one_modular_jet_batch`. -/
theorem unit_letters_imp_pattern_reads
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (ell n c : ℕ) [Fact ell.Prime] (hc : c ≤ n)
    (cl : A →ₗ[ℚ] (Fin c → ℚ)) (h : UnitLetters A cl ell) :
    ∃ (Z : Fin c → A) (R : Fin (n+1) → A) (D : Fin (n+1) → Fin c → ℤ),
      (∀ i, R i = highJets (R := ℚ) n c Z i) ∧
      (∑ i, R i = 0) ∧
      (∀ i, cl (R i) = highJets (R := ℚ) n c (fun k => cl (Z k)) i) ∧
      (∀ i j, cl (R i) j = (D i j : ℚ)) ∧
      (∀ i j, (D i j : ZMod ell) =
        highJets (R := ZMod ell) n c (GSTOwnerPrimeNativeBatch.unitPacket (ZMod ell) c) i j) := by
  obtain ⟨Z, M, hcl, hmod⟩ := h
  refine ⟨Z, (fun i => highJets (R := ℚ) n c Z i),
    (fun i j => highJets (R := ℤ) n c (fun k j' => M j' k) i j), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rfl
  · -- (a) balancedness: one application of highJets_charge_zero
    exact GSTOwnerBottSupportLanding.highJets_charge_zero (R := ℚ) n c hc Z
  · -- (b) read naturality: one application of highJets_natural
    intro i
    exact congrFun (highJets_natural cl n c Z) i
  · -- (c) rational read: the integer jet table of the letters
    intro i j
    show cl (highJets (R := ℚ) n c Z i) j = _
    have hn : cl (highJets (R := ℚ) n c Z i) = highJets (R := ℚ) n c (fun k => cl (Z k)) i :=
      congrFun (highJets_natural cl n c Z) i
    have hP : (fun k : Fin c => cl (Z k)) = (fun k j' => ((M j' k : ℤ) : ℚ)) := by
      funext k j'
      exact hcl j' k
    have hcast := highJets_cast (Int.castRingHom ℚ) n c (fun k j' => M j' k) i j
    have h2 : highJets (R := ℚ) n c (fun k j' => ((M j' k : ℤ) : ℚ)) i j
        = ((highJets (R := ℤ) n c (fun k j' => M j' k) i j : ℤ) : ℚ) := hcast.symm
    rw [hn, hP]
    exact h2
  · -- (c) mod-ell pattern: the shadow of the integer table is the unit packet
    intro i j
    show ((highJets (R := ℤ) n c (fun k j' => M j' k) i j : ℤ) : ZMod ell) = _
    have hP : (fun k j' => ((M j' k : ℤ) : ZMod ell))
        = GSTOwnerPrimeNativeBatch.unitPacket (ZMod ell) c := by
      funext k j'
      show ((M j' k : ℤ) : ZMod ell) = GSTOwnerPrimeNativeBatch.unitPacket (ZMod ell) c k j'
      rw [hmod j' k]
      by_cases hkj : k = j'
      · subst hkj
        rfl
      · simp only [GSTOwnerPrimeNativeBatch.unitPacket]
        rw [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne (Ne.symm hkj)]
    have hcast := highJets_cast (Int.castRingHom (ZMod ell)) n c (fun k j' => M j' k) i j
    have h2 : highJets (R := ZMod ell) n c (fun k j' => ((M j' k : ℤ) : ZMod ell)) i j
        = ((highJets (R := ℤ) n c (fun k j' => M j' k) i j : ℤ) : ZMod ell) := hcast.symm
    rw [← hP]
    exact h2.symm

/-- **Theorem C, converse (honest form).** Every family carrying the handoff
pattern delivers triangular letters: the receipt-addressed sub-family
`Z j := R (receiptAddress j)` with matrix `M i j := D (receiptAddress j) i`
has unit diagonal (`batch_diagonal`) and zero below-diagonal
(`batch_zero_below`) mod `ell`. -/
theorem pattern_imp_triangular_letters
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (ell n c : ℕ) [Fact ell.Prime] (hc : c ≤ n)
    (cl : A →ₗ[ℚ] (Fin c → ℚ))
    (R : Fin (n+1) → A) (D : Fin (n+1) → Fin c → ℤ)
    (hcl : ∀ i j, cl (R i) j = (D i j : ℚ))
    (hmod : ∀ i j, (D i j : ZMod ell) =
      highJets (R := ZMod ell) n c (GSTOwnerPrimeNativeBatch.unitPacket (ZMod ell) c) i j) :
    TriangularLetters A cl ell := by
  have hcn : c ≤ n + 1 := by omega
  refine ⟨(fun j => R (GSTOwnerPrimeNativeBatch.receiptAddress hcn j)),
    (fun i j => D (GSTOwnerPrimeNativeBatch.receiptAddress hcn j) i), ?_, ?_, ?_⟩
  · intro i j
    exact hcl _ _
  · intro i
    show ((D (GSTOwnerPrimeNativeBatch.receiptAddress hcn i) i : ℤ) : ZMod ell) = 1
    rw [hmod]
    exact GSTOwnerPrimeNativeBatch.batch_diagonal n c hcn i
  · intro i j hij
    show ((D (GSTOwnerPrimeNativeBatch.receiptAddress hcn j) i : ℤ) : ZMod ell) = 0
    rw [hmod]
    exact GSTOwnerPrimeNativeBatch.batch_zero_below n c hcn i j hij

/-- **Theorem C, converse (identity form).** Under the additional vanishing of
the above-diagonal receipt shadows mod `ell`, the pattern delivers full unit
letters. The extra hypothesis is genuine: the unit packet's high-jet table has
nonzero jet entries above the diagonal, so the pattern alone does not force
it. -/
theorem pattern_imp_unit_letters
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (ell n c : ℕ) [Fact ell.Prime] (hc : c ≤ n)
    (cl : A →ₗ[ℚ] (Fin c → ℚ))
    (R : Fin (n+1) → A) (D : Fin (n+1) → Fin c → ℤ)
    (hcl : ∀ i j, cl (R i) j = (D i j : ℚ))
    (hmod : ∀ i j, (D i j : ZMod ell) =
      highJets (R := ZMod ell) n c (GSTOwnerPrimeNativeBatch.unitPacket (ZMod ell) c) i j)
    (habove : ∀ i j, i < j →
      ((D (GSTOwnerPrimeNativeBatch.receiptAddress (show c ≤ n + 1 by omega) j) i : ℤ) :
        ZMod ell) = 0) :
    UnitLetters A cl ell := by
  have hcn : c ≤ n + 1 := by omega
  refine ⟨(fun j => R (GSTOwnerPrimeNativeBatch.receiptAddress hcn j)),
    (fun i j => D (GSTOwnerPrimeNativeBatch.receiptAddress hcn j) i), ?_, ?_⟩
  · intro i j
    exact hcl _ _
  · intro i j
    have hzero : ∀ i j : Fin c, j ≠ i →
        GSTOwnerPrimeNativeBatch.unitPacket (ZMod ell) c i j = 0 := by
      intro i j hne
      simp only [GSTOwnerPrimeNativeBatch.unitPacket]
      exact Pi.single_eq_of_ne hne (1 : ZMod ell)
    rcases lt_trichotomy j i with hji | hji | hji
    · show ((D (GSTOwnerPrimeNativeBatch.receiptAddress hcn j) i : ℤ) : ZMod ell)
          = GSTOwnerPrimeNativeBatch.unitPacket (ZMod ell) c i j
      rw [hmod, GSTOwnerPrimeNativeBatch.batch_zero_below n c hcn i j hji,
        hzero i j (ne_of_lt hji)]
    · rw [hji]
      show ((D (GSTOwnerPrimeNativeBatch.receiptAddress hcn i) i : ℤ) : ZMod ell)
          = GSTOwnerPrimeNativeBatch.unitPacket (ZMod ell) c i i
      rw [hmod, GSTOwnerPrimeNativeBatch.batch_diagonal n c hcn i]
      simp [GSTOwnerPrimeNativeBatch.unitPacket]
    · show ((D (GSTOwnerPrimeNativeBatch.receiptAddress hcn j) i : ℤ) : ZMod ell)
          = GSTOwnerPrimeNativeBatch.unitPacket (ZMod ell) c i j
      rw [habove i j hji, hzero i j (Ne.symm (ne_of_lt hji))]

/-- **The I-MODTATE gate, discharged by unit letters.** Unit letters generate
the handoff pattern (Theorem C forward), and the pattern is exactly what the
corpus batch theorem consumes (layer 1). -/
theorem surjective_of_unit_letters
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (ell n c : ℕ) [Fact ell.Prime] (hc : c ≤ n)
    (cl : A →ₗ[ℚ] (Fin c → ℚ)) (h : UnitLetters A cl ell) :
    Function.Surjective cl := by
  obtain ⟨Z, R, D, -, -, -, hcl, hmod⟩ :=
    unit_letters_imp_pattern_reads ell n c hc cl h
  exact GSTOwnerPrimeNativeBatch.universal_source_of_one_modular_jet_batch
    ell n c hc cl R D hcl hmod

/-- Triangular letters already suffice for surjectivity: this is the corpus
triangular batch theorem, fed with the honest converse. -/
theorem surjective_of_triangular_letters
    {A : Type*} [AddCommGroup A] [Module ℚ A]
    (ell c : ℕ) [Fact ell.Prime]
    (cl : A →ₗ[ℚ] (Fin c → ℚ)) (h : TriangularLetters A cl ell) :
    Function.Surjective cl := by
  obtain ⟨Z, M, hcl, hdiag, htri⟩ := h
  exact GSTOwnerPrimeNativeBatch.source_of_modular_triangular_reads
    ell c cl Z M hcl hdiag htri

end Letters

#check @UnitLetters
#check @TriangularLetters
#check @triangular_letters_of_unit_letters
#check @unit_letters_imp_pattern_reads
#check @pattern_imp_triangular_letters
#check @pattern_imp_unit_letters
#check @surjective_of_unit_letters
#check @surjective_of_triangular_letters

#print axioms jet_entrywise
#print axioms jet_cast
#print axioms highJets_cast
#print axioms triangular_letters_of_unit_letters
#print axioms unit_letters_imp_pattern_reads
#print axioms pattern_imp_triangular_letters
#print axioms pattern_imp_unit_letters
#print axioms surjective_of_unit_letters
#print axioms surjective_of_triangular_letters

end GSTPatternReduction
