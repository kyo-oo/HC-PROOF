import GSTCardinalTernaryCapacity
import CardinalWorldsV2

/-! The native geometry counterpart of the owner's handwritten
binary × ternary = mixed cardinal world law. -/
noncomputable section
open scoped BigOperators
open GSTCardinalTernaryCapacity

namespace GSTCardinalMixedRadixCapacity
variable {M : Type*} [AddCommGroup M] [Module ℚ M]

def radix {n : ℕ} (q : ℕ) (a : Fin n → ℤ) : Fin n → ZMod q :=
  fun i => (a i : ZMod q)

def nativeRadixSpace {n : ℕ} (q : ℕ) [NeZero q]
    (b : Module.Basis (Fin n) ℚ M) (U : Submodule ℚ M) :
    Submodule (ZMod q) (Fin n → ZMod q) where
  carrier := {v | ∃ a : Fin n → ℤ, integerPacket b a ∈ U ∧ radix q a = v}
  zero_mem' := by
    refine ⟨0, ?_, ?_⟩
    · simp [integerPacket]
    · ext i; simp [radix]
  add_mem' := by
    rintro x y ⟨a, ha, rfl⟩ ⟨c, hc, rfl⟩
    refine ⟨a+c, ?_, ?_⟩
    · rw [integerPacket_add]; exact U.add_mem ha hc
    · ext i; simp [radix]
  smul_mem' := by
    rintro k x ⟨a, ha, rfl⟩
    refine ⟨fun i => (k.val : ℤ) * a i, ?_, ?_⟩
    · rw [integerPacket_mul]; exact U.smul_mem _ ha
    · ext i; simp [radix, ZMod.natCast_val, smul_eq_mul]

/-- Exact mixed-world factorization for ACTUAL native source labels.
The integer carrier 3a+4c is a genuine rational-native combination:
its binary readout is that of a, ternary readout that of c. -/
def mixedRadixEquiv {n : ℕ} (b : Module.Basis (Fin n) ℚ M)
    (U : Submodule ℚ M) :
    nativeRadixSpace 6 b U ≃ nativeRadixSpace 2 b U × nativeRadixSpace 3 b U := by
  classical
  let e : ZMod 6 ≃+* ZMod 2 × ZMod 3 :=
    ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)
  let f : nativeRadixSpace 6 b U →
      nativeRadixSpace 2 b U × nativeRadixSpace 3 b U := fun v =>
    (⟨fun i => (e (v.1 i)).1, by
      rcases v.2 with ⟨a,ha,hv⟩
      refine ⟨a,ha,?_⟩
      funext i
      rw [← hv]
      change (a i : ZMod 2) = (e (a i : ZMod 6)).1
      rw [map_intCast]
      rfl⟩,
    ⟨fun i => (e (v.1 i)).2, by
      rcases v.2 with ⟨a,ha,hv⟩
      refine ⟨a,ha,?_⟩
      funext i
      rw [← hv]
      change (a i : ZMod 3) = (e (a i : ZMod 6)).2
      rw [map_intCast]
      rfl⟩)
  apply Equiv.ofBijective f
  constructor
  · intro v w h
    apply Subtype.ext
    funext i
    apply e.injective
    apply Prod.ext
    · exact congrArg (fun l : nativeRadixSpace 2 b U × nativeRadixSpace 3 b U => l.1.1 i) h
    · exact congrArg (fun l : nativeRadixSpace 2 b U × nativeRadixSpace 3 b U => l.2.1 i) h
  · rintro ⟨v,w⟩
    rcases v.2 with ⟨a,ha,hv⟩
    rcases w.2 with ⟨c,hc,hw⟩
    let z := fun i => 3*a i + 4*c i
    have hzU : integerPacket b z ∈ U := by
      change integerPacket b
        ((fun i => 3*a i) + (fun i => 4*c i)) ∈ U
      rw [integerPacket_add,integerPacket_mul,integerPacket_mul]
      exact U.add_mem (U.smul_mem _ ha) (U.smul_mem _ hc)
    refine ⟨⟨radix 6 z,⟨z,hzU,rfl⟩⟩,?_⟩
    apply Prod.ext
    · apply Subtype.ext
      funext i
      change (e (z i : ZMod 6)).1 = v.1 i
      rw [← hv]
      change (e (z i : ZMod 6)).1 = (a i : ZMod 2)
      rw [map_intCast]
      change ((z i : ℤ) : ZMod 2) = (a i : ZMod 2)
      simp only [z,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
      rw [show (3 : ZMod 2) = 1 from by decide,
        show (4 : ZMod 2) = 0 from by decide]
      simp
    · apply Subtype.ext
      funext i
      change (e (z i : ZMod 6)).2 = w.1 i
      rw [← hw]
      change (e (z i : ZMod 6)).2 = (c i : ZMod 3)
      rw [map_intCast]
      change ((z i : ℤ) : ZMod 3) = (c i : ZMod 3)
      simp only [z,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
      rw [show (3 : ZMod 3) = 0 from by decide,
        show (4 : ZMod 3) = 1 from by decide]
      simp

theorem mixedRadix_card {n : ℕ} (b : Module.Basis (Fin n) ℚ M)
    (U : Submodule ℚ M) :
    Nat.card (nativeRadixSpace 6 b U) =
      Nat.card (nativeRadixSpace 2 b U) * Nat.card (nativeRadixSpace 3 b U) := by
  rw [Nat.card_congr (mixedRadixEquiv b U), Nat.card_prod]

/-- Any prime-radix alphabet with every unit visible gives the
whole rational native space. The integer matrix of returned packets
is the identity modulo that prime, so its rational determinant
cannot vanish. -/
theorem native_top_of_radix_top {n : ℕ} (q : ℕ) [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin (n+1)) ℚ M) (U : Submodule ℚ M)
    (h : nativeRadixSpace q b U = ⊤) : U = ⊤ := by
  classical
  have hex (j : Fin (n+1)) :
      ∃ a : Fin (n+1) → ℤ, integerPacket b a ∈ U ∧
        radix q a = fun i => if i = j then 1 else 0 := by
    have hm : (fun i : Fin (n+1) => if i = j then (1: ZMod q) else 0) ∈
        nativeRadixSpace q b U := by rw [h]; trivial
    exact hm
  choose a ha hres using hex
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := fun i j => a j i
  have hmod : (Int.castRingHom (ZMod q)).mapMatrix A = 1 := by
    ext i j
    change (a j i : ZMod q) = (1 : Matrix _ _ (ZMod q)) i j
    rw [Matrix.one_apply]
    simpa [radix, eq_comm] using congrFun (hres j) i
  have hdet : A.det ≠ 0 := by
    intro hz
    have hh := (Int.castRingHom (ZMod q)).map_det A
    rw [hz, hmod, Matrix.det_one, map_zero] at hh
    exact zero_ne_one hh
  let B := (Int.castRingHom ℚ).mapMatrix A
  have hdetB : B.det ≠ 0 := by
    intro hz
    have hh := (Int.castRingHom ℚ).map_det A
    change (Int.castRingHom ℚ) A.det = B.det at hh
    rw [hz] at hh
    apply hdet
    change (A.det : ℚ) = 0 at hh
    exact_mod_cast hh
  have hli := Matrix.linearIndependent_cols_of_det_ne_zero hdetB
  have hker : b.equivFun.symm.toLinearMap.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr b.equivFun.symm.injective
  have hli' : LinearIndependent ℚ (fun j => integerPacket b (a j)) := by
    have hh := hli.map' b.equivFun.symm.toLinearMap hker
    have eq : (fun j => integerPacket b (a j)) =
        (⇑b.equivFun.symm.toLinearMap ∘ B.col) := by
      funext j
      rw [Function.comp_apply, LinearEquiv.coe_coe, Module.Basis.equivFun_symm_apply]
      rfl
    rw [eq]
    exact hh
  have hspan := hli'.span_eq_top_of_card_eq_finrank
    (Module.finrank_eq_card_basis b).symm
  apply top_unique
  rw [← hspan]
  exact Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact ha j)

/-- A proper native space cannot exceed the prime cardinal capacity. -/
theorem prime_capacity {n : ℕ} (q : ℕ) [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin (n+1)) ℚ M) (U : Submodule ℚ M) (h : U ≠ ⊤) :
    Nat.card (nativeRadixSpace q b U) ≤ q^n := by
  classical
  have hp : nativeRadixSpace q b U ≠ ⊤ := fun hq =>
    h (native_top_of_radix_top q b U hq)
  let : Fintype (nativeRadixSpace q b U) := Fintype.ofFinite _
  have hdim : Module.finrank (ZMod q) (nativeRadixSpace q b U) < n+1 := by
    simpa using Submodule.finrank_lt hp
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod q), ZMod.card]
  exact Nat.pow_le_pow_right (Fact.out : Nat.Prime q).pos (by omega)

/-- The author's original handwritten cardinal factor now bounds
genuine native mixed geometric labels, at ALL finite Hodge ranks. -/
theorem mixed_capacity_of_proper {n : ℕ}
    (b : Module.Basis (Fin (n+1)) ℚ M) (U : Submodule ℚ M) (h : U ≠ ⊤) :
    Nat.card (nativeRadixSpace 6 b U) ≤ 6^n := by
  have hb := prime_capacity 2 b U h
  have ht := prime_capacity 3 b U h
  have hm := CardinalWorldsV2.packet_mixed_reconstruct n
  change 6^n = 2^n * 3^n at hm
  rw [mixedRadix_card, hm]
  exact Nat.mul_le_mul hb ht

theorem native_top_of_mixed_capacity {n : ℕ}
    (b : Module.Basis (Fin (n+1)) ℚ M) (U : Submodule ℚ M)
    (h : 6^n < Nat.card (nativeRadixSpace 6 b U)) : U = ⊤ := by
  by_contra hn
  exact (not_lt_of_ge (mixed_capacity_of_proper b U hn)) h

/-- Full native rational geometry gives every radix label, including
the composite mixed radix. This is the converse of the capacity law. -/
theorem nativeRadixSpace_of_top {n : ℕ} (q : ℕ) [NeZero q]
    (b : Module.Basis (Fin n) ℚ M) :
    nativeRadixSpace q b ⊤ = ⊤ := by
  apply top_unique
  intro v _
  refine ⟨fun i => ((v i).val : ℤ), ?_, ?_⟩
  · trivial
  · funext i
    simp [radix,ZMod.natCast_val]

theorem nativeRadix_card_of_top {n : ℕ} (q : ℕ) [NeZero q]
    (b : Module.Basis (Fin n) ℚ M) :
    Nat.card (nativeRadixSpace q b ⊤) = q^n := by
  rw [nativeRadixSpace_of_top]
  rw [Nat.card_congr (Submodule.topEquiv :
    (⊤ : Submodule (ZMod q) (Fin n → ZMod q)) ≃ₗ[ZMod q]
      (Fin n → ZMod q)).toEquiv]
  simp [Nat.card_eq_fintype_card]

theorem native_top_iff_prime_capacity {n : ℕ} (q : ℕ) [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin (n+1)) ℚ M) (U : Submodule ℚ M) :
    U = ⊤ ↔ q^n < Nat.card (nativeRadixSpace q b U) := by
  constructor
  · intro h
    rw [h,nativeRadix_card_of_top]
    exact Nat.pow_lt_pow_right (Fact.out : Nat.Prime q).one_lt (by omega)
  · intro h
    by_contra hn
    exact (not_lt_of_ge (prime_capacity q b U hn)) h

theorem native_top_iff_mixed_capacity {n : ℕ}
    (b : Module.Basis (Fin (n+1)) ℚ M) (U : Submodule ℚ M) :
    U = ⊤ ↔ 6^n < Nat.card (nativeRadixSpace 6 b U) := by
  constructor
  · intro h
    rw [h,nativeRadix_card_of_top]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · exact native_top_of_mixed_capacity b U

#print axioms native_top_iff_prime_capacity
#print axioms native_top_iff_mixed_capacity

section RecurrentRadices
variable {S : Type*}

/-- Arbitrary-radix recurring geometry labels on distinct worlds. -/
def radixRecurrentLabels {n : ℕ} (q : ℕ) [NeZero q]
    (small : Set S → Prop) (b : Module.Basis (Fin n) ℚ M)
    (U : S → Submodule ℚ M) : Set (Fin n → ZMod q) :=
  {v | ¬ small {s | v ∈ nativeRadixSpace q b (U s)}}

/-- No particular representative of a residue label is prescribed:
all integer carry packets across the worlds are considered together. -/
theorem radix_recurrent_land {n : ℕ} (q : ℕ) [NeZero q]
    (small : Set S → Prop)
    (mono : ∀ {s t : Set S}, s ⊆ t → small t → small s)
    (unions : ∀ {I : Type} [Countable I] (E : I → Set S),
      (∀ i, small (E i)) → small (⋃ i, E i))
    (b : Module.Basis (Fin n) ℚ M) (U : S → Submodule ℚ M)
    (central : Submodule ℚ M)
    (returnLaw : ∀ x, ¬ small {s | x ∈ U s} → x ∈ central) :
    radixRecurrentLabels q small b U ⊆ nativeRadixSpace q b central := by
  intro v hv
  change ¬ small {s | v ∈ nativeRadixSpace q b (U s)} at hv
  by_contra hn
  let I := {a : Fin n → ℤ // radix q a = v}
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

theorem radix_recurrent_card_le {n : ℕ} (q : ℕ) [NeZero q]
    (small : Set S → Prop)
    (mono : ∀ {s t : Set S}, s ⊆ t → small t → small s)
    (unions : ∀ {I : Type} [Countable I] (E : I → Set S),
      (∀ i, small (E i)) → small (⋃ i, E i))
    (b : Module.Basis (Fin n) ℚ M) (U : S → Submodule ℚ M)
    (central : Submodule ℚ M)
    (returnLaw : ∀ x, ¬ small {s | x ∈ U s} → x ∈ central) :
    Nat.card (radixRecurrentLabels q small b U) ≤
      Nat.card (nativeRadixSpace q b central) := by
  let f : radixRecurrentLabels q small b U → nativeRadixSpace q b central :=
    fun v => ⟨v.1,radix_recurrent_land q small mono unions b U central returnLaw v.2⟩
  apply Nat.card_le_card_of_injective f
  intro a c h
  apply Subtype.ext
  exact congrArg (fun x : nativeRadixSpace q b central => x.val) h

/-- In the BINARY owner world only 2^n+1 labels are required
for n+1 independent addresses. More generally any prime works. -/
theorem native_top_of_recurrent_prime_capacity {n : ℕ}
    (q : ℕ) [Fact (Nat.Prime q)]
    (small : Set S → Prop)
    (mono : ∀ {s t : Set S}, s ⊆ t → small t → small s)
    (unions : ∀ {I : Type} [Countable I] (E : I → Set S),
      (∀ i, small (E i)) → small (⋃ i, E i))
    (b : Module.Basis (Fin (n+1)) ℚ M) (U : S → Submodule ℚ M)
    (central : Submodule ℚ M)
    (returnLaw : ∀ x, ¬ small {s | x ∈ U s} → x ∈ central)
    (h : q^n < Nat.card (radixRecurrentLabels q small b U)) :
    central = ⊤ := by
  by_contra hn
  have hc := radix_recurrent_card_le q small mono unions b U central returnLaw
  exact (not_lt_of_ge (hc.trans (prime_capacity q b central hn))) h

theorem native_top_of_recurrent_mixed_capacity {n : ℕ}
    (small : Set S → Prop)
    (mono : ∀ {s t : Set S}, s ⊆ t → small t → small s)
    (unions : ∀ {I : Type} [Countable I] (E : I → Set S),
      (∀ i, small (E i)) → small (⋃ i, E i))
    (b : Module.Basis (Fin (n+1)) ℚ M) (U : S → Submodule ℚ M)
    (central : Submodule ℚ M)
    (returnLaw : ∀ x, ¬ small {s | x ∈ U s} → x ∈ central)
    (h : 6^n < Nat.card (radixRecurrentLabels 6 small b U)) :
    central = ⊤ :=
  native_top_of_mixed_capacity b central
    (lt_of_lt_of_le h (radix_recurrent_card_le 6 small mono unions b U central returnLaw))

#print axioms radix_recurrent_land
#print axioms native_top_of_recurrent_prime_capacity
#print axioms native_top_of_recurrent_mixed_capacity

end RecurrentRadices

/-- The maximum pure-ambient readout population at a three-channel
chart is the radix itself. For the owner's binary world, three
arbitrary labels force a genuine exceptional address. -/
theorem exceptional_readout_of_many_radix_labels (q : ℕ) [NeZero q]
    (L : Set (Fin 3 → ZMod q)) (h : q < Nat.card L) :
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
  let f : L → ZMod q := fun v => v.1 0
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
  have h3 : Nat.card (ZMod q) = q := by simp [Nat.card_eq_fintype_card]
  omega

#print axioms exceptional_readout_of_many_radix_labels

#print axioms native_top_of_radix_top
#print axioms native_top_of_mixed_capacity

#print axioms mixedRadix_card
end GSTCardinalMixedRadixCapacity
