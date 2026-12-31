import Mathlib

/-!
# GLM (Session 036) — the single-word obligation, made exact

GLM-proposed laws, abstract, independent of the owner's statements.
Mathlib is the only dependency.

* `GLMSingleWord.hodgeOrbit_mem_range` : an honest letter's Hodge orbit never leaves
  `range cl` (the naturality square of a cycle-class operator pair).
* `GLMSingleWord.le_range_of_cyclic`    : a cyclic honest orbit forces any fibre it spans
  into `range cl` — for honest letters, spanning IS the Hodge statement.
* `GLMSingleWord.pow_mem_of_sub_sq`     : a word `W` with `(W - c•1)^2 = 0` has Krylov span
  of rank at most two.
* `GLMSingleWord.witness_not_cyclic`    : a world where every basis target has an honest
  (word, seed), the Hodge statement holds, and NO single word is cyclic. The common-word
  obligation is strictly stronger than "a cycle for each target".
* `GLMSingleWord.witness_no_push`      : the abstract Quanta-Flux push fails at the witness
  world although Hodge holds there: the push is strictly stronger than the Hodge statement.
* `GLMSingleWord.pow_mem_of_quadratic` : a word with `W² = c • W` has Krylov span of rank at
  most two; `GLMSingleWord.smulRight_span_le` specialises this to the rank-one shape
  `v ↦ f v • β` of the owner's `quadricFoldOperatorOf` (the cohomology operator of
  `rulingCompositePair`). That candidate word is cyclic only on fibres of rank at most two.
* `GLMSingleWord.blind_subtraction`     : a read blind to the whole native image cannot see
  subtraction of old packets.
-/

set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

namespace GLMSingleWord

/-! ## 1. Honest letters -/

section Honest

variable {F C : Type*} [AddCommGroup F] [Module ℚ F] [AddCommGroup C] [Module ℚ C]

/-- An *honest letter*: a cycle operator and a cohomology operator that commute with the
cycle-class map `cl` (the naturality square of a cycle-class operator pair). -/
structure HonestLetter (cl : C →ₗ[ℚ] F) where
  cyc : C →ₗ[ℚ] C
  coh : F →ₗ[ℚ] F
  natural : cl ∘ₗ cyc = coh ∘ₗ cl

variable (cl : C →ₗ[ℚ] F) (T : HonestLetter cl)

/-- The native orbit of a seed cycle. -/
def nativeOrbit (z : C) : ℕ → C
  | 0 => z
  | n + 1 => T.cyc (nativeOrbit z n)

/-- The Hodge orbit of the seed's class. -/
def hodgeOrbit (z : C) : ℕ → F
  | 0 => cl z
  | n + 1 => T.coh (hodgeOrbit z n)

theorem hodgeOrbit_eq (z : C) (n : ℕ) :
    hodgeOrbit cl T z n = cl (nativeOrbit cl T z n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [hodgeOrbit, nativeOrbit, ih]
      exact (LinearMap.congr_fun T.natural (nativeOrbit cl T z n)).symm

/-- Every Hodge-orbit term is a cycle class. -/
theorem hodgeOrbit_mem_range (z : C) (n : ℕ) :
    hodgeOrbit cl T z n ∈ LinearMap.range cl :=
  ⟨nativeOrbit cl T z n, (hodgeOrbit_eq cl T z n).symm⟩

/-- The whole orbit span lies in the algebraic part. -/
theorem span_orbit_le_range (z : C) :
    Submodule.span ℚ (Set.range (hodgeOrbit cl T z)) ≤ LinearMap.range cl :=
  Submodule.span_le.2 (Set.range_subset_iff.2 (hodgeOrbit_mem_range cl T z))

/-- For honest letters a spanning orbit at a seed forces every class of the spanned fibre
to be a cycle class: spanning is the Hodge statement at that weight. -/
theorem le_range_of_cyclic (z : C) (Fib : Submodule ℚ F)
    (hspan : Fib ≤ Submodule.span ℚ (Set.range (hodgeOrbit cl T z))) :
    Fib ≤ LinearMap.range cl :=
  hspan.trans (span_orbit_le_range cl T z)

/-- A cyclic honest orbit makes the cycle-class map surjective. -/
theorem range_eq_top_of_cyclic (z : C)
    (h : Submodule.span ℚ (Set.range (hodgeOrbit cl T z)) = ⊤) :
    LinearMap.range cl = ⊤ :=
  top_le_iff.1 (h ▸ span_orbit_le_range cl T z)

end Honest

/-! ## 2. Nilpotent words have small Krylov spans -/

section Krylov

variable {F : Type*} [AddCommGroup F] [Module ℚ F]

/-- If `K` contains `z` and is `W`-invariant, it contains the whole orbit. -/
theorem pow_apply_mem_of_invariant (W : Module.End ℚ F) (K : Submodule ℚ F) (z : F)
    (hz : z ∈ K) (hinv : ∀ w ∈ K, W w ∈ K) (n : ℕ) : (W ^ n) z ∈ K := by
  induction n with
  | zero => simpa [pow_zero, Module.End.one_apply] using hz
  | succ n ih => simpa [pow_succ', Module.End.mul_apply] using hinv _ ih

/-- Pointwise form of `(W - c•1)^2 = 0`: the second iterate of `W` is a linear combination
of the first iterate and the point. -/
theorem W_sq_apply (W : Module.End ℚ F) (c : ℚ)
    (h : (W - c • (1 : Module.End ℚ F)) ^ 2 = 0) (x : F) :
    W (W x) = c • W x + (c • W x - (c * c) • x) := by
  have h0 : ((W - c • (1 : Module.End ℚ F)) ^ 2) x = 0 := by
    rw [h]
    rfl
  rw [pow_two, Module.End.mul_apply] at h0
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
    LinearMap.map_smul, smul_sub, smul_smul] at h0
  rw [sub_sub] at h0
  exact sub_eq_zero.mp h0

/-- The Krylov span of a word with `(W - c•1)^2 = 0` has rank at most two. -/
theorem pow_mem_of_sub_sq (W : Module.End ℚ F) (c : ℚ)
    (h : (W - c • (1 : Module.End ℚ F)) ^ 2 = 0) (z : F) (n : ℕ) :
    (W ^ n) z ∈ Submodule.span ℚ (Set.range (![z, W z] : Fin 2 → F)) := by
  have hz : z ∈ Submodule.span ℚ (Set.range (![z, W z] : Fin 2 → F)) := by
    have := Submodule.subset_span (R := ℚ) (s := Set.range (![z, W z] : Fin 2 → F))
      (Set.mem_range_self 0)
    rwa [Matrix.cons_val_zero] at this
  have hWz : W z ∈ Submodule.span ℚ (Set.range (![z, W z] : Fin 2 → F)) := by
    have := Submodule.subset_span (R := ℚ) (s := Set.range (![z, W z] : Fin 2 → F))
      (Set.mem_range_self 1)
    rwa [Matrix.cons_val_one, Matrix.cons_val_zero] at this
  have hWWz : W (W z) ∈ Submodule.span ℚ (Set.range (![z, W z] : Fin 2 → F)) := by
    rw [W_sq_apply W c h z]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hWz)
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ hWz) (Submodule.smul_mem _ _ hz))
  apply pow_apply_mem_of_invariant W _ z hz
  intro w hw
  refine Submodule.span_induction (fun v hv => ?_) ?_ ?_ ?_ hw
  · obtain ⟨i, rfl⟩ := hv
    fin_cases i
    · simpa using hWz
    · simpa using hWWz
  · simp
  · intro u v _ _ hu hv
    rw [LinearMap.map_add]
    exact Submodule.add_mem _ hu hv
  · intro a u _ hu
    rw [LinearMap.map_smul]
    exact Submodule.smul_mem _ _ hu

end Krylov

/-! ## 3. The witness world: Hodge holds, every target has a word, no single word is cyclic -/

section Witness

/-- The witness fibre: basis `1 = e₀`, `x = e₁`, `y = e₂`. -/
abbrev Wit := Fin 3 → ℚ

/-- `X : 1 ↦ x` (the first honest letter). -/
noncomputable def X : Wit →ₗ[ℚ] Wit where
  toFun w := ![0, w 0, 0]
  map_add' a b := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r a := by funext i; fin_cases i <;> simp <;> ring

/-- `Y : 1 ↦ y` (the second honest letter). -/
noncomputable def Y : Wit →ₗ[ℚ] Wit where
  toFun w := ![0, 0, w 0]
  map_add' a b := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r a := by funext i; fin_cases i <;> simp <;> ring

/-- The honest letters at this world: the cycle-class map is the identity. -/
noncomputable def XL : HonestLetter (LinearMap.id : Wit →ₗ[ℚ] Wit) where
  cyc := X
  coh := X
  natural := by ext w; rfl

noncomputable def YL : HonestLetter (LinearMap.id : Wit →ₗ[ℚ] Wit) where
  cyc := Y
  coh := Y
  natural := by ext w; rfl

theorem X_apply (w : Wit) : X w = ![0, w 0, 0] := rfl

theorem Y_apply (w : Wit) : Y w = ![0, 0, w 0] := rfl

theorem X_sq (w : Wit) : X (X w) = 0 := by
  rw [X_apply, X_apply]
  funext i
  fin_cases i <;> simp

theorem Y_sq (w : Wit) : Y (Y w) = 0 := by
  rw [Y_apply, Y_apply]
  funext i
  fin_cases i <;> simp

theorem X_Y_sq (w : Wit) : X (Y w) = 0 := by
  rw [Y_apply, X_apply]
  funext i
  fin_cases i <;> simp

theorem Y_X_sq (w : Wit) : Y (X w) = 0 := by
  rw [X_apply, Y_apply]
  funext i
  fin_cases i <;> simp

/-- Products of scalar multiples of two letters that kill each other vanish. -/
theorem smul_mul_smul_eq_zero (U V : Wit →ₗ[ℚ] Wit) (h : ∀ w, U (V w) = 0) (a b : ℚ) :
    (a • U) * (b • V) = 0 := by
  apply LinearMap.ext
  intro w
  have e1 : ((a • U) * (b • V)) w = a • (b • U (V w)) := by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.map_smul]
  rw [e1, h w, smul_zero, smul_zero, LinearMap.zero_apply]

theorem one_apply_X : X (Pi.single 0 1) = Pi.single 1 1 := by
  rw [X_apply]
  funext i
  fin_cases i <;> simp [Pi.single_apply]

theorem one_apply_Y : Y (Pi.single 0 1) = Pi.single 2 1 := by
  rw [Y_apply]
  funext i
  fin_cases i <;> simp [Pi.single_apply]

/-- A word: any ℚ-combination of the two letters and the identity. -/
noncomputable def word (c a b : ℚ) : Module.End ℚ Wit :=
  c • (1 : Module.End ℚ Wit) + (a • X + b • Y)

theorem word_apply (c a b : ℚ) (w : Wit) :
    word c a b w = c • w + a • X w + b • Y w := by
  simp only [word, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, add_assoc]

/-- Every word of the witness world is a scalar plus a square-zero letter. -/
theorem word_sub_sq (c a b : ℚ) :
    (word c a b - c • (1 : Module.End ℚ Wit)) ^ 2 = 0 := by
  have hXX : (a • X) * (a • X) = 0 := smul_mul_smul_eq_zero X X X_sq a a
  have hYY : (b • Y) * (b • Y) = 0 := smul_mul_smul_eq_zero Y Y Y_sq b b
  have hXY : (a • X) * (b • Y) = 0 := smul_mul_smul_eq_zero X Y X_Y_sq a b
  have hYX : (b • Y) * (a • X) = 0 := smul_mul_smul_eq_zero Y X Y_X_sq b a
  have hsub : word c a b - c • (1 : Module.End ℚ Wit) = a • X + b • Y := by
    rw [word, add_sub_cancel_left]
  rw [hsub, pow_two, add_mul, mul_add, mul_add, hXX, hXY, hYX, hYY]
  simp

/-- **The obstruction.** At the witness world no word has a cyclic orbit, although every
basis target is reached by an honest (word, seed). -/
theorem witness_not_cyclic (c a b : ℚ) (z : Wit) :
    Submodule.span ℚ (Set.range (fun n => ((word c a b) ^ n) z)) ≠ ⊤ := by
  intro htop
  have hle : Submodule.span ℚ (Set.range (![z, word c a b z] : Fin 2 → Wit)) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← htop]
    refine Submodule.span_le.2 (Set.range_subset_iff.2 ?_)
    intro n
    exact pow_mem_of_sub_sq _ c (word_sub_sq c a b) z n
  have hcard := finrank_span_le_card (R := ℚ)
    (Set.range (![z, word c a b z] : Fin 2 → Wit))
  have hcr : Fintype.card (Set.range (![z, word c a b z] : Fin 2 → Wit)) ≤ 2 := by
    simpa using Fintype.card_range_le (![z, word c a b z] : Fin 2 → Wit)
  rw [Set.toFinset_card, hle, finrank_top, Module.finrank_fin_fun] at hcard
  omega

/-- Every basis target of the witness world is reached by an honest (word, seed). -/
theorem target_x : (word 0 1 0) (Pi.single 0 1) = Pi.single 1 1 := by
  rw [word_apply]
  simp [one_apply_X]

theorem target_y : (word 0 0 1) (Pi.single 0 1) = Pi.single 2 1 := by
  rw [word_apply]
  simp [one_apply_Y]

/-- At the witness world the Hodge statement holds: every class is a cycle class. -/
theorem witness_hodge : LinearMap.range (LinearMap.id : Wit →ₗ[ℚ] Wit) = ⊤ :=
  LinearMap.range_id

/-- At the witness world no word moves the pivot `x` anywhere: the pivot is killed by both
letters. -/
theorem witness_push_fails (c a b : ℚ) :
    (word c a b) (![0, 1, 0] : Wit) = c • (![0, 1, 0] : Wit) := by
  rw [word_apply]
  have hx : X (![0, 1, 0] : Wit) = 0 := by
    rw [X_apply]
    funext i
    fin_cases i <;> simp
  have hy : Y (![0, 1, 0] : Wit) = 0 := by
    rw [Y_apply]
    funext i
    fin_cases i <;> simp
  rw [hx, hy, smul_zero, smul_zero, add_zero, add_zero]

/-- **The Quanta-Flux obstruction, abstracted.** In the witness world every word is
licensed and every vector is a native pulse. The class `e₀` is seen by the reading
`q = proj₀`; the pivot `x` is silent to `q` and read by `d = proj₁`; and NO word moves the
pivot into sight of `q`. The push `∃ A, licensed ∧ quiet ∧ q (A z) ≠ 0` fails at this
world although the Hodge statement holds there. A fresh native pulse with `q (cl Z) ≠ 0`
exists (`Z = e₀`) but is not the image of the pivot under any word. -/
theorem witness_no_push :
    (LinearMap.proj 0 : Wit →ₗ[ℚ] ℚ) (![1, 0, 0] : Wit) ≠ 0 ∧
    (LinearMap.proj 0 : Wit →ₗ[ℚ] ℚ) (![0, 1, 0] : Wit) = 0 ∧
    (LinearMap.proj 1 : Wit →ₗ[ℚ] ℚ) (![0, 1, 0] : Wit) ≠ 0 ∧
    ∀ c a b : ℚ, (LinearMap.proj 0 : Wit →ₗ[ℚ] ℚ)
      ((word c a b) (![0, 1, 0] : Wit)) = 0 := by
  refine ⟨?_, ?_, ?_, fun c a b => ?_⟩
  · simp
  · simp
  · simp
  · rw [witness_push_fails c a b]
    simp

end Witness

/-! ## 4. Rank-one words: the shape of the owner's fold operator -/

section RankOne

variable {F : Type*} [AddCommGroup F] [Module ℚ F]

/-- Pointwise form of `W * W = c • W`. -/
theorem pow_apply_of_quadratic (W : Module.End ℚ F) (c : ℚ) (h : W * W = c • W) (z : F)
    (n : ℕ) : (W ^ n) (W (W z)) = c • (W ^ n) (W z) := by
  have hWW : W (W z) = c • W z := by
    have hz := LinearMap.congr_fun h z
    rwa [Module.End.mul_apply, LinearMap.smul_apply] at hz
  induction n with
  | zero => simpa using hWW
  | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, map_smul]

/-- A word with `W * W = c • W` (a quadratic minimal polynomial) has Krylov span of rank at
most two: its whole orbit from `z` lies in `span {z, W z}`. -/
theorem pow_mem_of_quadratic (W : Module.End ℚ F) (c : ℚ) (h : W * W = c • W) (z : F) :
    ∀ n, (W ^ n) z ∈ Submodule.span ℚ (Set.range (![z, W z] : Fin 2 → F)) := by
  have hz : z ∈ Submodule.span ℚ (Set.range (![z, W z] : Fin 2 → F)) := by
    have := Submodule.subset_span (R := ℚ) (s := Set.range (![z, W z] : Fin 2 → F))
      (Set.mem_range_self 0)
    rwa [Matrix.cons_val_zero] at this
  have hWz : W z ∈ Submodule.span ℚ (Set.range (![z, W z] : Fin 2 → F)) := by
    have := Submodule.subset_span (R := ℚ) (s := Set.range (![z, W z] : Fin 2 → F))
      (Set.mem_range_self 1)
    rwa [Matrix.cons_val_one, Matrix.cons_val_zero] at this
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases n with _ | _ | k
      · exact hz
      · exact hWz
      · have e1 : W ^ (k + 2) = W ^ k * (W * W) := by
          rw [pow_add, pow_two]
        have e2 : W ^ (k + 1) = W ^ k * W := pow_succ W k
        have e : (W ^ (k + 2)) z = c • (W ^ (k + 1)) z := by
          rw [e1, e2, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
            pow_apply_of_quadratic W c h z k]
        rw [e]
        exact Submodule.smul_mem _ _ (ih (k + 1) (by omega))

/-- The rank-one word `v ↦ f v • β` (the shape of the owner's `quadricFoldOperatorOf`,
GSTQuadricRulingLetterSupply.lean:139-145) satisfies `W * W = f β • W`. -/
theorem smulRight_sq (f : F →ₗ[ℚ] ℚ) (β : F) :
    (LinearMap.smulRight f β : Module.End ℚ F) * (LinearMap.smulRight f β : Module.End ℚ F) =
      f β • (LinearMap.smulRight f β : Module.End ℚ F) := by
  ext v
  simp [LinearMap.smulRight_apply, Module.End.mul_apply, LinearMap.smul_apply, map_smul,
    smul_smul, mul_comm]

/-- The whole Krylov span of a word with `W * W = c • W` lies in `span {z, W z}`. -/
theorem span_le_of_quadratic (W : Module.End ℚ F) (c : ℚ) (h : W * W = c • W) (z : F) :
    Submodule.span ℚ (Set.range (fun n => (W ^ n) z)) ≤
      Submodule.span ℚ (Set.range (![z, W z] : Fin 2 → F)) :=
  Submodule.span_le.2 (Set.range_subset_iff.2 (pow_mem_of_quadratic W c h z))

/-- **Obstruction on the candidate word.** The Krylov span of a rank-one word from any seed
lies in `span {z, β}`. A rank-one word is cyclic only on fibres of rank at most two. -/
theorem smulRight_span_le (f : F →ₗ[ℚ] ℚ) (β : F) (z : F) :
    Submodule.span ℚ (Set.range (fun n => ((LinearMap.smulRight f β : Module.End ℚ F) ^ n) z)) ≤
      Submodule.span ℚ (Set.range (![z, β] : Fin 2 → F)) := by
  refine (span_le_of_quadratic _ (f β) (smulRight_sq f β) z).trans ?_
  refine Submodule.span_le.2 (Set.range_subset_iff.2 ?_)
  intro i
  fin_cases i
  · simpa using Submodule.subset_span (R := ℚ) (s := Set.range (![z, β] : Fin 2 → F))
      (Set.mem_range_self (0 : Fin 2))
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, LinearMap.smulRight_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (R := ℚ)
      (s := Set.range (![z, β] : Fin 2 → F)) (Set.mem_range_self (1 : Fin 2)))

/-- A rank-one word is cyclic on `F` only if `finrank F ≤ 2`. -/
theorem finrank_le_two_of_cyclic_smulRight [FiniteDimensional ℚ F] (f : F →ₗ[ℚ] ℚ) (β : F)
    (z : F) (hcyc : Submodule.span ℚ (Set.range
      (fun n => ((LinearMap.smulRight f β : Module.End ℚ F) ^ n) z)) = ⊤) :
    Module.finrank ℚ F ≤ 2 := by
  classical
  have h := smulRight_span_le (F := F) f β z
  rw [hcyc] at h
  have h2 := Submodule.finrank_mono (R := ℚ) h
  rw [finrank_top ℚ F] at h2
  have hcard := finrank_span_le_card (R := ℚ) (Set.range (![z, β] : Fin 2 → F))
  have hcr : Fintype.card (Set.range (![z, β] : Fin 2 → F)) ≤ 2 := by
    simpa using Fintype.card_range_le (![z, β] : Fin 2 → F)
  rw [Set.toFinset_card] at hcard
  omega

end RankOne

/-! ## 5. Blind reads -/

section Blind

variable {F C : Type*} [AddCommGroup F] [Module ℚ F] [AddCommGroup C] [Module ℚ C]

/-- A read blind to the whole native image sees no change when old packets are subtracted. -/
theorem blind_subtraction (q : F →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] F) (α : F) (Z : C)
    (hblind : ∀ W : C, q (cl W) = 0) : q (α - cl Z) = q α := by
  rw [map_sub, hblind, sub_zero]

/-- Two pulses differing only by sign are separated by `q` exactly when `q` already sees
the packet: arithmetic separation of signs is not geometric separation. -/
theorem sign_separation_iff (q : F →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] F) (Z : C) :
    q (cl Z) = q (cl (-Z)) ↔ q (cl Z) = 0 := by
  rw [map_neg, map_neg]
  constructor
  · intro h
    have h2 : (2 : ℚ) * q (cl Z) = 0 := by linarith
    linarith
  · intro h
    rw [h, neg_zero]

end Blind

#print axioms hodgeOrbit_mem_range
#print axioms le_range_of_cyclic
#print axioms range_eq_top_of_cyclic
#print axioms pow_mem_of_sub_sq
#print axioms witness_not_cyclic
#print axioms witness_hodge
#print axioms witness_push_fails
#print axioms witness_no_push
#print axioms blind_subtraction
#print axioms sign_separation_iff
#print axioms pow_mem_of_quadratic
#print axioms smulRight_sq
#print axioms span_le_of_quadratic
#print axioms smulRight_span_le
#print axioms finrank_le_two_of_cyclic_smulRight

end GLMSingleWord
