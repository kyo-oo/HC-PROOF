import GSTCardinalMixedRadixCapacity
import CardinalWorldsV2

/-!
# Mixed-radix capacity domination — no enlargement (Law 10)

Wave-7 farm module (lane 7-c). The composite (mixed 2·3) radix never
enlarges the capacity discharge frontier of the owner's recurrent-label
population law:

* **Law 10a (carrier embeddings).** The recurrent label populations
  satisfy `|rec₂| ≤ |rec₆|` and `|rec₃| ≤ |rec₆|` — the population does
  grow under the Chinese-remainder carriers `z = 3a` and `z = 4c` (the
  corpus's own carrier of `GSTCardinalMixedRadixCapacity`).
* **Law 10b (CRT bound).** `|rec₆| ≤ |rec₂| · |rec₃|`: a
  mixed-recurrent label has both components recurrent, and the
  component map is injective by the Chinese remainder theorem.
* **Law 10c (domination dichotomy).** `6^n < |rec₆|` implies
  `2^n < |rec₂|` or `3^n < |rec₃|`. Consequently, whenever the corpus's
  `native_top_of_recurrent_mixed_capacity` fires, one of its prime
  siblings `native_top_of_recurrent_prime_capacity` already fired at
  radix 2 or 3: the composite radix is a convenient packaging, never a
  stronger gate.

The exact population sandwich `max(|rec₂|,|rec₃|) ≤ |rec₆| ≤
|rec₂|·|rec₃|` is recorded. Meta-law (wave-6 discovery lane): adelic
mixing helps exactly where the discipline is existential (windows) and
is void where the discipline is cardinal (capacity); every future
capacity proposal must be checked against this domination.
-/

noncomputable section
open scoped BigOperators
open GSTCardinalTernaryCapacity
open GSTCardinalMixedRadixCapacity

namespace GSTRadixCapacityDomination

variable {M : Type*} [AddCommGroup M] [Module ℚ M]
variable {S : Type*}

/-- The fixed 2·3 Chinese-remainder ring equivalence for the mixed
radix (the carrier frame of `mixedRadixEquiv`). -/
abbrev crEquiv : ZMod 6 ≃+* ZMod 2 × ZMod 3 :=
  ZMod.chineseRemainder (show Nat.Coprime 2 3 by decide)

/-! ## Law 10b: the mixed recurrent labels inject into the prime product -/

/-- Every mixed-radix native label has both prime components native. -/
theorem primeComponent_mem_of_mixed_mem {n : ℕ} (b : Module.Basis (Fin n) ℚ M)
    (W : Submodule ℚ M) {v : Fin n → ZMod 6}
    (hv : v ∈ nativeRadixSpace 6 b W) :
    (fun i => (crEquiv (v i)).1) ∈ nativeRadixSpace 2 b W ∧
    (fun i => (crEquiv (v i)).2) ∈ nativeRadixSpace 3 b W := by
  obtain ⟨a, haW, hrad⟩ := hv
  refine ⟨⟨a, haW, ?_⟩, ⟨a, haW, ?_⟩⟩
  · funext i
    rw [← hrad]
    change (a i : ZMod 2) = (crEquiv (a i : ZMod 6)).1
    rw [map_intCast]
    rfl
  · funext i
    rw [← hrad]
    change (a i : ZMod 3) = (crEquiv (a i : ZMod 6)).2
    rw [map_intCast]
    rfl

/-- The binary component of a mixed-recurrent label is recurrent. -/
theorem binaryRecurrent_of_mixedRecurrent {n : ℕ}
    (small : Set S → Prop)
    (mono : ∀ {s t : Set S}, s ⊆ t → small t → small s)
    (unions : ∀ {I : Type} [Countable I] (E : I → Set S),
      (∀ i, small (E i)) → small (⋃ i, E i))
    (b : Module.Basis (Fin n) ℚ M) (U : S → Submodule ℚ M)
    (v : radixRecurrentLabels 6 small b U) :
    (fun i => (crEquiv (v.1 i)).1) ∈ radixRecurrentLabels 2 small b U := by
  have h1 : ¬ small
      {s | (fun i => (crEquiv (v.1 i)).1) ∈ nativeRadixSpace 2 b (U s)} := by
    intro hsmall
    refine v.2 (mono ?_ hsmall)
    intro s hs
    exact (primeComponent_mem_of_mixed_mem b (U s) hs).1
  exact h1

/-- The ternary component of a mixed-recurrent label is recurrent. -/
theorem ternaryRecurrent_of_mixedRecurrent {n : ℕ}
    (small : Set S → Prop)
    (mono : ∀ {s t : Set S}, s ⊆ t → small t → small s)
    (unions : ∀ {I : Type} [Countable I] (E : I → Set S),
      (∀ i, small (E i)) → small (⋃ i, E i))
    (b : Module.Basis (Fin n) ℚ M) (U : S → Submodule ℚ M)
    (v : radixRecurrentLabels 6 small b U) :
    (fun i => (crEquiv (v.1 i)).2) ∈ radixRecurrentLabels 3 small b U := by
  have h1 : ¬ small
      {s | (fun i => (crEquiv (v.1 i)).2) ∈ nativeRadixSpace 3 b (U s)} := by
    intro hsmall
    refine v.2 (mono ?_ hsmall)
    intro s hs
    exact (primeComponent_mem_of_mixed_mem b (U s) hs).2
  exact h1

/-- The component map on recurrent labels is injective (Chinese
remainder, per coordinate). -/
theorem radixRecurrentLabels_mixed_inj {n : ℕ}
    (small : Set S → Prop)
    (mono : ∀ {s t : Set S}, s ⊆ t → small t → small s)
    (unions : ∀ {I : Type} [Countable I] (E : I → Set S),
      (∀ i, small (E i)) → small (⋃ i, E i))
    (b : Module.Basis (Fin n) ℚ M) (U : S → Submodule ℚ M) :
    Function.Injective
      (fun v : radixRecurrentLabels 6 small b U =>
        ((⟨fun i => (crEquiv (v.1 i)).1,
            binaryRecurrent_of_mixedRecurrent small mono unions b U v⟩
          : radixRecurrentLabels 2 small b U),
         (⟨fun i => (crEquiv (v.1 i)).2,
            ternaryRecurrent_of_mixedRecurrent small mono unions b U v⟩
          : radixRecurrentLabels 3 small b U))) := by
  intro v w h
  have h' : ((⟨fun i => (crEquiv (v.1 i)).1,
            binaryRecurrent_of_mixedRecurrent small mono unions b U v⟩
          : radixRecurrentLabels 2 small b U),
         (⟨fun i => (crEquiv (v.1 i)).2,
            ternaryRecurrent_of_mixedRecurrent small mono unions b U v⟩
          : radixRecurrentLabels 3 small b U))
      = ((⟨fun i => (crEquiv (w.1 i)).1,
            binaryRecurrent_of_mixedRecurrent small mono unions b U w⟩
          : radixRecurrentLabels 2 small b U),
         (⟨fun i => (crEquiv (w.1 i)).2,
            ternaryRecurrent_of_mixedRecurrent small mono unions b U w⟩
          : radixRecurrentLabels 3 small b U)) := h
  apply Subtype.ext
  funext i
  have h1 : (crEquiv (v.1 i)).1 = (crEquiv (w.1 i)).1 :=
    congrArg (fun x : radixRecurrentLabels 2 small b U => x.1 i) (congrArg Prod.fst h')
  have h2 : (crEquiv (v.1 i)).2 = (crEquiv (w.1 i)).2 :=
    congrArg (fun x : radixRecurrentLabels 3 small b U => x.1 i) (congrArg Prod.snd h')
  have h3 : crEquiv (v.1 i) = crEquiv (w.1 i) := Prod.ext h1 h2
  exact crEquiv.injective h3

/-- The CRT bound on recurrent label populations (Law 10b). -/
theorem radixRecurrentLabels_mixed_card_le {n : ℕ}
    (small : Set S → Prop)
    (mono : ∀ {s t : Set S}, s ⊆ t → small t → small s)
    (unions : ∀ {I : Type} [Countable I] (E : I → Set S),
      (∀ i, small (E i)) → small (⋃ i, E i))
    (b : Module.Basis (Fin n) ℚ M) (U : S → Submodule ℚ M) :
    Nat.card (radixRecurrentLabels 6 small b U) ≤
      Nat.card (radixRecurrentLabels 2 small b U) *
      Nat.card (radixRecurrentLabels 3 small b U) := by
  have hinj := radixRecurrentLabels_mixed_inj small mono unions b U
  have h := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_prod] at h

/-! ## Law 10c: the domination dichotomy -/

/-- Whenever the mixed discharge threshold is crossed, a prime sibling
already crossed its own: the composite radix never enlarges the
discharge frontier. -/
theorem prime_discharge_of_mixed_discharge {n : ℕ}
    (small : Set S → Prop)
    (mono : ∀ {s t : Set S}, s ⊆ t → small t → small s)
    (unions : ∀ {I : Type} [Countable I] (E : I → Set S),
      (∀ i, small (E i)) → small (⋃ i, E i))
    (b : Module.Basis (Fin (n+1)) ℚ M)
    (U : S → Submodule ℚ M)
    (h : 6^n < Nat.card (radixRecurrentLabels 6 small b U)) :
    2^n < Nat.card (radixRecurrentLabels 2 small b U) ∨
    3^n < Nat.card (radixRecurrentLabels 3 small b U) := by
  by_contra hcon
  push_neg at hcon
  have hle := radixRecurrentLabels_mixed_card_le small mono unions b U
  have hm : 6^n = 2^n * 3^n := by
    have h6 := CardinalWorldsV2.packet_mixed_reconstruct n
    change 6^n = 2^n * 3^n at h6
    exact h6
  have h1 : Nat.card (radixRecurrentLabels 6 small b U) ≤ 6^n := by
    rw [hm]
    exact hle.trans (Nat.mul_le_mul hcon.1 hcon.2)
  omega

/-- The mixed capacity discharge is a corollary of the prime
discharges: the same conclusion already follows at radix 2 or 3. -/
theorem central_top_of_mixed_discharge {n : ℕ}
    (small : Set S → Prop)
    (mono : ∀ {s t : Set S}, s ⊆ t → small t → small s)
    (unions : ∀ {I : Type} [Countable I] (E : I → Set S),
      (∀ i, small (E i)) → small (⋃ i, E i))
    (b : Module.Basis (Fin (n+1)) ℚ M)
    (U : S → Submodule ℚ M) (central : Submodule ℚ M)
    (returnLaw : ∀ x, ¬ small {s | x ∈ U s} → x ∈ central)
    (h : 6^n < Nat.card (radixRecurrentLabels 6 small b U)) :
    central = ⊤ := by
  rcases prime_discharge_of_mixed_discharge small mono unions b U h with h2 | h3
  · exact native_top_of_recurrent_prime_capacity 2 small mono unions b U central
      returnLaw h2
  · exact native_top_of_recurrent_prime_capacity 3 small mono unions b U central
      returnLaw h3

/-! ## Law 10a: the carrier embeddings (the population does grow) -/

/-- A ternary native label realized at a world gives the mixed label
`CRT(0, w)` realized there too: the integer carrier is `4c` (zero mod
two, unit mod three — the corpus's own carrier pair). -/
theorem mixedLabel_mem_of_ternary_mem {n : ℕ} (b : Module.Basis (Fin n) ℚ M)
    (W : Submodule ℚ M) {w : Fin n → ZMod 3}
    (hw : w ∈ nativeRadixSpace 3 b W) :
    (fun i => crEquiv.symm ((0 : ZMod 2), w i)) ∈ nativeRadixSpace 6 b W := by
  obtain ⟨c, hcW, hc3⟩ := hw
  refine ⟨fun i => (4 : ℤ) * c i, ?_, ?_⟩
  · rw [integerPacket_mul]
    exact W.smul_mem _ hcW
  · funext i
    simp only [radix]
    apply crEquiv.injective
    have hs : crEquiv (crEquiv.symm ((0 : ZMod 2), w i)) = ((0 : ZMod 2), w i) :=
      RingEquiv.apply_symm_apply crEquiv ((0 : ZMod 2), w i)
    rw [hs, map_intCast]
    apply Prod.ext
    · change (Int.cast ((4 : ℤ) * c i) : ZMod 2) = 0
      push_cast
      rw [show (4 : ZMod 2) = 0 from by decide]
      ring
    · change (Int.cast ((4 : ℤ) * c i) : ZMod 3) = w i
      push_cast
      rw [show (4 : ZMod 3) = 1 from by decide, one_mul]
      exact congrFun hc3 i

/-- A binary native label realized at a world gives the mixed label
`CRT(w, 0)` realized there too: the integer carrier is `3a` (unit mod
two, zero mod three). -/
theorem mixedLabel_mem_of_binary_mem {n : ℕ} (b : Module.Basis (Fin n) ℚ M)
    (W : Submodule ℚ M) {w : Fin n → ZMod 2}
    (hw : w ∈ nativeRadixSpace 2 b W) :
    (fun i => crEquiv.symm (w i, (0 : ZMod 3))) ∈ nativeRadixSpace 6 b W := by
  obtain ⟨c, hcW, hc2⟩ := hw
  refine ⟨fun i => (3 : ℤ) * c i, ?_, ?_⟩
  · rw [integerPacket_mul]
    exact W.smul_mem _ hcW
  · funext i
    simp only [radix]
    apply crEquiv.injective
    have hs : crEquiv (crEquiv.symm (w i, (0 : ZMod 3))) = (w i, (0 : ZMod 3)) :=
      RingEquiv.apply_symm_apply crEquiv (w i, (0 : ZMod 3))
    rw [hs, map_intCast]
    apply Prod.ext
    · change (Int.cast ((3 : ℤ) * c i) : ZMod 2) = w i
      push_cast
      rw [show (3 : ZMod 2) = 1 from by decide, one_mul]
      exact congrFun hc2 i
    · change (Int.cast ((3 : ℤ) * c i) : ZMod 3) = 0
      push_cast
      rw [show (3 : ZMod 3) = 0 from by decide]
      ring

/-- The ternary recurrent labels embed into the mixed ones (Law 10a). -/
theorem carrier_embedding_ternary {n : ℕ}
    (small : Set S → Prop)
    (mono : ∀ {s t : Set S}, s ⊆ t → small t → small s)
    (unions : ∀ {I : Type} [Countable I] (E : I → Set S),
      (∀ i, small (E i)) → small (⋃ i, E i))
    (b : Module.Basis (Fin n) ℚ M) (U : S → Submodule ℚ M) :
    Nat.card (radixRecurrentLabels 3 small b U) ≤
      Nat.card (radixRecurrentLabels 6 small b U) := by
  have hrec : ∀ w : radixRecurrentLabels 3 small b U,
      (fun i => crEquiv.symm ((0 : ZMod 2), w.1 i)) ∈
        radixRecurrentLabels 6 small b U := by
    intro w
    have h1 : ¬ small
        {s | (fun i => crEquiv.symm ((0 : ZMod 2), w.1 i))
          ∈ nativeRadixSpace 6 b (U s)} := by
      intro hsmall
      refine w.2 (mono ?_ hsmall)
      intro s hs
      exact mixedLabel_mem_of_ternary_mem b (U s) hs
    exact h1
  have hinj : Function.Injective
      (fun w : radixRecurrentLabels 3 small b U =>
        (⟨fun i => crEquiv.symm ((0 : ZMod 2), w.1 i), hrec w⟩
          : radixRecurrentLabels 6 small b U)) := by
    intro v w h
    have hfun : (fun i => crEquiv.symm ((0 : ZMod 2), v.1 i))
        = (fun i => crEquiv.symm ((0 : ZMod 2), w.1 i)) :=
      congrArg Subtype.val h
    apply Subtype.ext
    funext i
    have hpair : ((0 : ZMod 2), v.1 i) = ((0 : ZMod 2), w.1 i) :=
      crEquiv.symm.injective (congrFun hfun i)
    exact congrArg Prod.snd hpair
  exact Nat.card_le_card_of_injective _ hinj

/-- The binary recurrent labels embed into the mixed ones (Law 10a). -/
theorem carrier_embedding_binary {n : ℕ}
    (small : Set S → Prop)
    (mono : ∀ {s t : Set S}, s ⊆ t → small t → small s)
    (unions : ∀ {I : Type} [Countable I] (E : I → Set S),
      (∀ i, small (E i)) → small (⋃ i, E i))
    (b : Module.Basis (Fin n) ℚ M) (U : S → Submodule ℚ M) :
    Nat.card (radixRecurrentLabels 2 small b U) ≤
      Nat.card (radixRecurrentLabels 6 small b U) := by
  have hrec : ∀ w : radixRecurrentLabels 2 small b U,
      (fun i => crEquiv.symm (w.1 i, (0 : ZMod 3))) ∈
        radixRecurrentLabels 6 small b U := by
    intro w
    have h1 : ¬ small
        {s | (fun i => crEquiv.symm (w.1 i, (0 : ZMod 3)))
          ∈ nativeRadixSpace 6 b (U s)} := by
      intro hsmall
      refine w.2 (mono ?_ hsmall)
      intro s hs
      exact mixedLabel_mem_of_binary_mem b (U s) hs
    exact h1
  have hinj : Function.Injective
      (fun w : radixRecurrentLabels 2 small b U =>
        (⟨fun i => crEquiv.symm (w.1 i, (0 : ZMod 3)), hrec w⟩
          : radixRecurrentLabels 6 small b U)) := by
    intro v w h
    have hfun : (fun i => crEquiv.symm (v.1 i, (0 : ZMod 3)))
        = (fun i => crEquiv.symm (w.1 i, (0 : ZMod 3))) :=
      congrArg Subtype.val h
    apply Subtype.ext
    funext i
    have hpair : (v.1 i, (0 : ZMod 3)) = (w.1 i, (0 : ZMod 3)) :=
      crEquiv.symm.injective (congrFun hfun i)
    exact congrArg Prod.fst hpair
  exact Nat.card_le_card_of_injective _ hinj

#print axioms radixRecurrentLabels_mixed_inj
#print axioms radixRecurrentLabels_mixed_card_le
#print axioms prime_discharge_of_mixed_discharge
#print axioms central_top_of_mixed_discharge
#print axioms carrier_embedding_ternary
#print axioms carrier_embedding_binary

end GSTRadixCapacityDomination
