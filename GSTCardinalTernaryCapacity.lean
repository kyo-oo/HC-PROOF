import Mathlib

/-! Cardinal capacity of genuine native worldtrace packets.
The readout is the ternary residue of an integral coordinate vector.
No particular coordinate unit is required as an input. -/

noncomputable section
open scoped BigOperators

namespace GSTCardinalTernaryCapacity

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

def integerPacket {n : ℕ} (b : Module.Basis (Fin n) ℚ M)
    (a : Fin n → ℤ) : M :=
  ∑ i, (a i : ℚ) • b i

def residue {n : ℕ} (a : Fin n → ℤ) : Fin n → ZMod 3 :=
  fun i => (a i : ZMod 3)

theorem integerPacket_add {n : ℕ} (b : Module.Basis (Fin n) ℚ M)
    (a c : Fin n → ℤ) :
    integerPacket b (a + c) = integerPacket b a + integerPacket b c := by
  unfold integerPacket
  simp [Pi.add_apply, Int.cast_add, add_smul, Finset.sum_add_distrib]

theorem integerPacket_mul {n : ℕ} (b : Module.Basis (Fin n) ℚ M)
    (k : ℤ) (a : Fin n → ℤ) :
    integerPacket b (fun i => k * a i) = (k : ℚ) • integerPacket b a := by
  unfold integerPacket
  simp [Int.cast_mul, Finset.smul_sum, smul_smul]

/-- All ternary labels genuinely supported by the native space, with
arbitrary integral carry packets, form a ternary linear subspace. -/
def nativeResidueSpace {n : ℕ} (b : Module.Basis (Fin n) ℚ M)
    (U : Submodule ℚ M) : Submodule (ZMod 3) (Fin n → ZMod 3) where
  carrier := {v | ∃ a : Fin n → ℤ, integerPacket b a ∈ U ∧ residue a = v}
  zero_mem' := by
    refine ⟨0, ?_, ?_⟩
    · simp [integerPacket]
    · ext i; simp [residue]
  add_mem' := by
    rintro x y ⟨a, ha, rfl⟩ ⟨c, hc, rfl⟩
    refine ⟨a+c, ?_, ?_⟩
    · rw [integerPacket_add]; exact U.add_mem ha hc
    · ext i; simp [residue]
  smul_mem' := by
    rintro k x ⟨a, ha, rfl⟩
    refine ⟨fun i => (k.val : ℤ) * a i, ?_, ?_⟩
    · rw [integerPacket_mul]; exact U.smul_mem _ ha
    · ext i
      simp [residue, ZMod.natCast_val, smul_eq_mul]

/-- The exact maximum number of ternary labels in a proper ternary
subspace of n+1 independent addresses is 3^n. -/
theorem proper_capacity {n : ℕ}
    (D : Submodule (ZMod 3) (Fin (n+1) → ZMod 3))
    (hD : D ≠ ⊤) : Nat.card D ≤ 3^n := by
  classical
  let : Fintype D := Fintype.ofFinite _
  have hdim : Module.finrank (ZMod 3) D < n+1 := by
    simpa using Submodule.finrank_lt hD
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 3),
    ZMod.card]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Sharpness: the missing first address gives exactly 3^n available
labels at every finite rank, not just at experimental ranks. -/
theorem capacity_is_sharp (n : ℕ) :
    ∃ D : Submodule (ZMod 3) (Fin (n+1) → ZMod 3),
      D ≠ ⊤ ∧ Nat.card D = 3^n := by
  classical
  let D : Submodule (ZMod 3) (Fin (n+1) → ZMod 3) :=
    LinearMap.ker (LinearMap.proj (0 : Fin (n+1)))
  have hD : D ≠ ⊤ := by
    intro h
    have ht : (fun _ : Fin (n+1) => (1 : ZMod 3)) ∈ D := by rw [h]; trivial
    change (1 : ZMod 3) = 0 at ht
    exact one_ne_zero ht
  let e : (Fin n → ZMod 3) ≃ D :=
    { toFun := fun f => ⟨Fin.cases 0 f, by simp [D]⟩
      invFun := fun v i => v.1 i.succ
      left_inv := by intro f; funext i; simp
      right_inv := by
        intro v
        apply Subtype.ext
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · have hv : v.1 0 = 0 := v.2
          simpa using hv.symm
        · simp }
  refine ⟨D,hD,?_⟩
  rw [← Nat.card_congr e]
  simp [Nat.card_eq_fintype_card]

/-- Cardinality threshold: an actual set of more than 3^n different
native ternary labels automatically contains every ternary unit. -/
theorem residueSpace_top_of_capacity {n : ℕ}
    (b : Module.Basis (Fin (n+1)) ℚ M) (U : Submodule ℚ M)
    (h : 3^n < Nat.card (nativeResidueSpace b U)) :
    nativeResidueSpace b U = ⊤ := by
  by_contra hn
  exact (not_lt_of_ge (proper_capacity _ hn)) h

/-- A unit returns as one genuine packet with integral carry, not
an assumed exact basis cycle. -/
theorem unit_of_residueSpace_top {n : ℕ}
    (b : Module.Basis (Fin n) ℚ M) (U : Submodule ℚ M)
    (h : nativeResidueSpace b U = ⊤) (j : Fin n) :
    ∃ d : Fin n → ℤ, b j + (3 : ℚ) • integerPacket b d ∈ U := by
  classical
  let e : Fin n → ℤ := fun i => if i = j then 1 else 0
  have he : residue e ∈ nativeResidueSpace b U := by rw [h]; trivial
  rcases he with ⟨a, ha, hea⟩
  have hd : ∀ i, ∃ q : ℤ, a i = e i + 3*q := by
    intro i
    have hi : (a i : ZMod 3) = (e i : ZMod 3) := congrFun hea i
    have hzero : ((a i - e i : ℤ) : ZMod 3) = 0 := by simp [hi]
    obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hzero
    refine ⟨q, ?_⟩
    omega
  choose d hd using hd
  have heq : a = e + fun i => 3 * d i := by
    funext i; exact hd i
  have hepacket : integerPacket b e = b j := by
    simp [integerPacket, e, eq_comm]
  rw [heq, integerPacket_add, integerPacket_mul, hepacket] at ha
  exact ⟨d, ha⟩

section CardinalReturn
variable {S : Type*}

/-- A source label may have different carry packets on different worlds.
A label is recurrent if its actual supporting worlds are not negligible. -/
def recurrentLabels {n : ℕ} (small : Set S → Prop)
    (b : Module.Basis (Fin n) ℚ M) (U : S → Submodule ℚ M) :
    Set (Fin n → ZMod 3) :=
  {v | ¬ small {s | v ∈ nativeResidueSpace b (U s)}}

/-- Countably many carry packets exhaust all integer realizations of a
fixed label. One actual packet must return to the original chart if
the recurrent-world law holds. -/
theorem recurrentLabels_land {n : ℕ} (small : Set S → Prop)
    (mono : ∀ {s t : Set S}, s ⊆ t → small t → small s)
    (unions : ∀ {I : Type} [Countable I] (E : I → Set S),
      (∀ i, small (E i)) → small (⋃ i, E i))
    (b : Module.Basis (Fin n) ℚ M) (U : S → Submodule ℚ M)
    (central : Submodule ℚ M)
    (returnLaw : ∀ x, ¬ small {s | x ∈ U s} → x ∈ central) :
    recurrentLabels small b U ⊆ nativeResidueSpace b central := by
  intro v hv
  change ¬ small {s | v ∈ nativeResidueSpace b (U s)} at hv
  by_contra hn
  let I := {a : Fin n → ℤ // residue a = v}
  let E : I → Set S := fun a => {s | integerPacket b a.1 ∈ U s}
  have hsmall : ∀ a, small (E a) := by
    intro a
    by_contra h
    exact hn ⟨a.1, returnLaw _ h, a.2⟩
  apply hv
  apply mono _ (unions E hsmall)
  intro s hs
  rcases hs with ⟨a,ha,hav⟩
  exact Set.mem_iUnion.mpr ⟨⟨a,hav⟩,ha⟩

/-- A SINGLE cardinal lower bound, irrespective of which labels recur
or how the carry packets vary across all worlds, returns all units. -/
theorem units_of_recurrent_capacity {n : ℕ} (small : Set S → Prop)
    (mono : ∀ {s t : Set S}, s ⊆ t → small t → small s)
    (unions : ∀ {I : Type} [Countable I] (E : I → Set S),
      (∀ i, small (E i)) → small (⋃ i, E i))
    (b : Module.Basis (Fin (n+1)) ℚ M) (U : S → Submodule ℚ M)
    (central : Submodule ℚ M)
    (returnLaw : ∀ x, ¬ small {s | x ∈ U s} → x ∈ central)
    (hcapacity : 3^n < Nat.card (recurrentLabels small b U)) :
    ∀ j, ∃ d : Fin (n+1) → ℤ,
      b j + (3 : ℚ) • integerPacket b d ∈ central := by
  have hland := recurrentLabels_land small mono unions b U central returnLaw
  let f : recurrentLabels small b U → nativeResidueSpace b central :=
    fun v => ⟨v.1, hland v.2⟩
  have hf : Function.Injective f := by
    intro a c h
    apply Subtype.ext
    exact congrArg (fun x : nativeResidueSpace b central => x.val) h
  have hc := Nat.card_le_card_of_injective f hf
  exact unit_of_residueSpace_top b central
    (residueSpace_top_of_capacity b central (lt_of_lt_of_le hcapacity hc))

/-- In the three-channel GST block, four distinct labels force a
nonzero residue in one of the two exceptional addresses. -/
theorem exceptional_readout_of_four_labels (L : Set (Fin 3 → ZMod 3))
    (h : 3 < Nat.card L) :
    ∃ v ∈ L, v 1 ≠ 0 ∨ v 2 ≠ 0 := by
  classical
  by_contra hn
  have hz : ∀ v ∈ L, v 1 = 0 ∧ v 2 = 0 := by
    intro v hv
    by_contra hh
    apply hn
    refine ⟨v,hv,?_⟩
    push Not at hh
    by_cases h1 : v 1 = 0
    · exact Or.inr (hh h1)
    · exact Or.inl h1
  let f : L → ZMod 3 := fun v => v.1 0
  have hf : Function.Injective f := by
    intro a c hac
    have ha := hz a.1 a.2
    have hc := hz c.1 c.2
    apply Subtype.ext
    funext i
    fin_cases i
    · exact hac
    · simpa using ha.1.trans hc.1.symm
    · simpa using ha.2.trans hc.2.symm
  have hb := Nat.card_le_card_of_injective f hf
  have h3 : Nat.card (ZMod 3) = 3 := by simp [Nat.card_eq_fintype_card]
  omega

#print axioms exceptional_readout_of_four_labels

#print axioms recurrentLabels_land
#print axioms units_of_recurrent_capacity
end CardinalReturn

#print axioms proper_capacity
#print axioms capacity_is_sharp
#print axioms unit_of_residueSpace_top
end GSTCardinalTernaryCapacity
