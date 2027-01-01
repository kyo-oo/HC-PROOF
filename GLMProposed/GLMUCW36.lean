import Mathlib

/-!
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (universal-GST construction, GLM worker 36, item E.36)

# The probe / landing lemma, abstract form

Mathlib only (pinned v4.33.0-rc2), no repository import, NEVER compiled here (no toolchain).
Scene: `E` a ℚ-vector space, `B : E →ₗ[ℚ] E →ₗ[ℚ] ℚ` a curried bilinear form (the cup product
followed by integration) and `pairLeft B x = fun y => B y x`, the functional "pair against
`x`".  A detector is `pairLeft B β` for a dual class `β`; a conductor letter is the rank-one
operator `x ↦ B x δ • c` (the owner's `g.smulRight y` shape).

* (1) TYPE SELECTION (W25 Lemma 5): the detector reads Hodge-type classes only through the
  Hodge component `β_H` of its dual class (`type_selection`, `detector_type_selection`,
  `detector_of_mem_K_kills_H`); `hodgeComponent_unique` makes `β_H` well defined.
* (2) CONDUCTOR READ (W25 §5.4): the letter read is `B x δ * B c β_H` (`conductor_read`);
  the seeing dichotomy and the nonzero landing (`conductor_dichotomy`,
  `conductor_dichotomy_eqOn`, `conductor_read_ne_zero`); a seeing conductor is not a scalar
  multiple of `β_H` (`seeing_conductor_not_detector_class`).
* (3) DEFINITE PAIRING (W17 §c `primitive_definite`): `definite_self_pairing_ne_zero`,
  `definite_functional_reads`, `sign_ne_zero`; FAILURE for the indefinite form of
  signature `(1,1)`: `exB_signature`, `exv_ne_zero`, `exB_self`, `exB_indefinite`.
* (4) RADICAL (W20 §6): `GRadical`, `mem_GRadical_iff_span`, `mem_GRadical_iff`,
  `radical_dichotomy`, `radical_eq_bot_iff`.
NOT proved here (geometry): the Hodge decomposition `β = β_H + β_K` and `E = H ⊕ K`,
primitivity, the Hodge–Riemann sign rule, the licence of any letter.
-/

namespace GLMUC36

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

/-- The probe attached to a class `x`: the functional `y ↦ B y x`. -/
def pairLeft (B : E →ₗ[ℚ] E →ₗ[ℚ] ℚ) (x : E) : E →ₗ[ℚ] ℚ := LinearMap.flip B x

theorem pairLeft_apply (B : E →ₗ[ℚ] E →ₗ[ℚ] ℚ) (x y : E) : pairLeft B x y = B y x := rfl

/-! ### (1) Type selection (W25 Lemma 5, abstract) -/

section TypeSelection

variable (B : E →ₗ[ℚ] E →ₗ[ℚ] ℚ)

/-- (1) TYPE SELECTION.  `H` is the Hodge part, `K` its orthogonal complement (`hHK`), and
the dual class of the detector splits as `β = β_H + β_K` with `β_H ∈ H`, `β_K ∈ K`.  On a
Hodge-type class `x ∈ H` the pairing `B x β` is the pairing with `β_H` alone: the non-Hodge
components of `β` are invisible. -/
theorem type_selection {H K : Submodule ℚ E} (hHK : ∀ x ∈ H, ∀ y ∈ K, B x y = 0)
    {β βH βK : E} (hβ : β = βH + βK) (hH : βH ∈ H) (hK : βK ∈ K) {x : E} (hx : x ∈ H) :
    B x β = B x βH := by
  rw [hβ, LinearMap.map_add, hHK x hx βK hK, add_zero]

/-- Detector form: `pairLeft B β` and `pairLeft B βH` agree on all of `H` (W25 §5.3: "`q` and
`q_H` agree on `range cl`" whenever `range cl ≤ H`). -/
theorem detector_type_selection {H K : Submodule ℚ E} (hHK : ∀ x ∈ H, ∀ y ∈ K, B x y = 0)
    {β βH βK : E} (hβ : β = βH + βK) (hH : βH ∈ H) (hK : βK ∈ K) {x : E} (hx : x ∈ H) :
    pairLeft B β x = pairLeft B βH x := by
  rw [pairLeft_apply, pairLeft_apply, type_selection B hHK hβ hH hK hx]

/-- A dual class lying in `K` (no Hodge component) is invisible on `H`. -/
theorem detector_of_mem_K_kills_H {H K : Submodule ℚ E} (hHK : ∀ x ∈ H, ∀ y ∈ K, B x y = 0)
    {β : E} (hβ : β ∈ K) {x : E} (hx : x ∈ H) : pairLeft B β x = 0 := by
  rw [pairLeft_apply]
  exact hHK x hx β hβ

/-- The Hodge component is unique when `H` and `K` meet only at `0` (with `H ⊔ K = ⊤` this
is the decomposition `E = H ⊕ K`). -/
theorem hodgeComponent_unique {H K : Submodule ℚ E} (hdj : Disjoint H K)
    {βH βK βH' βK' : E} (hH : βH ∈ H) (hK : βK ∈ K) (hH' : βH' ∈ H) (hK' : βK' ∈ K)
    (h : βH + βK = βH' + βK') : βH = βH' := by
  have hk : βH - βH' ∈ K := by
    have h1 : βH - βH' = (βH + βK) - (βH' + βK) := by abel
    have h2 : (βH + βK) - (βH' + βK) = βK' - βK := by rw [h]; abel
    rw [h1, h2]
    exact Submodule.sub_mem _ hK' hK
  have hmem : βH - βH' ∈ H ⊓ K :=
    Submodule.mem_inf.2 ⟨Submodule.sub_mem _ hH hH', hk⟩
  rw [disjoint_iff.1 hdj] at hmem
  exact sub_eq_zero.1 (Submodule.mem_bot.1 hmem)

end TypeSelection

/-! ### (2) The conductor read (W25 §5.4) -/

section Conductor

variable (B : E →ₗ[ℚ] E →ₗ[ℚ] ℚ)

/-- The conductor letter with conductor class `δ` (of complementary type) and output class
`c`: the rank-one operator `x ↦ B x δ • c`. -/
def conductorLetter (δ c : E) : Module.End ℚ E := (pairLeft B δ).smulRight c

theorem conductorLetter_apply (δ c x : E) : conductorLetter B δ c x = B x δ • c := rfl

/-- (2) PRODUCT FORMULA.  The detector `pairLeft B β` reads the conductor letter as the
product of the conductor pairing `B x δ` and the Hodge-visible pairing `B c β_H` of the
output class `c ∈ H`. -/
theorem conductor_read {H K : Submodule ℚ E} (hHK : ∀ x ∈ H, ∀ y ∈ K, B x y = 0)
    {β βH βK : E} (hβ : β = βH + βK) (hH : βH ∈ H) (hK : βK ∈ K) {c : E} (hc : c ∈ H)
    (δ x : E) :
    pairLeft B β (conductorLetter B δ c x) = B x δ * B c βH := by
  rw [conductorLetter_apply, LinearMap.map_smul, smul_eq_mul, pairLeft_apply,
    type_selection B hHK hβ hH hK hc]

/-- DICHOTOMY at `x` for a family `A'` of conductor classes: some conductor pairs
nontrivially with `x` iff the pairing functional `fun δ => B x δ` does not vanish on `A'`. -/
theorem conductor_dichotomy (x : E) (A' : Set E) :
    (∃ δ ∈ A', B x δ ≠ 0) ↔ ¬ ∀ δ ∈ A', B x δ = 0 := by
  constructor
  · rintro ⟨δ, hδ, hne⟩ hvan
    exact hne (hvan δ hδ)
  · intro h
    by_contra hc
    apply h
    intro δ hδ
    by_contra hne
    exact hc ⟨δ, hδ, hne⟩

/-- The same dichotomy with "does not vanish on `A'`" read as `¬ Set.EqOn … 0 A'`. -/
theorem conductor_dichotomy_eqOn (x : E) (A' : Set E) :
    (∃ δ ∈ A', B x δ ≠ 0) ↔ ¬ Set.EqOn (fun δ => B x δ) 0 A' := by
  rw [conductor_dichotomy B x A']
  exact Iff.rfl

/-- CONSEQUENCE (the landing): a conductor that sees `x` and an output class that the
detector sees through `β_H` give a nonzero letter read. -/
theorem conductor_read_ne_zero {H K : Submodule ℚ E} (hHK : ∀ x ∈ H, ∀ y ∈ K, B x y = 0)
    {β βH βK : E} (hβ : β = βH + βK) (hH : βH ∈ H) (hK : βK ∈ K) {c : E} (hc : c ∈ H)
    (hcβ : B c βH ≠ 0) {x δ : E} (hδ : B x δ ≠ 0) :
    pairLeft B β (conductorLetter B δ c x) ≠ 0 := by
  rw [conductor_read B hHK hβ hH hK hc δ x]
  exact mul_ne_zero hδ hcβ

/-- W25 §5.3: when the detector is blind at `x` through `β_H`, a conductor class that sees
`x` is not a scalar multiple of the detector's own Hodge class. -/
theorem seeing_conductor_not_detector_class {βH x δ : E} (h0 : B x βH = 0)
    (hδ : B x δ ≠ 0) (a : ℚ) : δ ≠ a • βH := by
  intro h
  apply hδ
  rw [h, LinearMap.map_smul, smul_eq_mul, h0, mul_zero]

end Conductor

/-! ### (3) Definite pairing (W17 §c) and the failure for indefinite forms -/

section Definite

variable (B : E →ₗ[ℚ] E →ₗ[ℚ] ℚ)

/-- (3) DEFINITE PAIRING.  If `σ • B` is positive definite on the primitive part `P`, every
nonzero `x ∈ P` has nonzero self-pairing. -/
theorem definite_self_pairing_ne_zero (P : Submodule ℚ E) (σ : ℚ)
    (hdef : ∀ x ∈ P, x ≠ 0 → 0 < σ * B x x) {x : E} (hx : x ∈ P) (hne : x ≠ 0) :
    B x x ≠ 0 := by
  intro h0
  have hpos := hdef x hx hne
  rw [h0, mul_zero] at hpos
  exact lt_irrefl _ hpos

/-- LANDING: the functional `fun y => B y x` does not kill `x`, hence is nonzero. -/
theorem definite_functional_reads (P : Submodule ℚ E) (σ : ℚ)
    (hdef : ∀ x ∈ P, x ≠ 0 → 0 < σ * B x x) {x : E} (hx : x ∈ P) (hne : x ≠ 0) :
    pairLeft B x x ≠ 0 ∧ pairLeft B x ≠ 0 := by
  have h1 := definite_self_pairing_ne_zero B P σ hdef hx hne
  refine ⟨?_, fun h0 => ?_⟩
  · rw [pairLeft_apply]
    exact h1
  apply h1
  show pairLeft B x x = 0
  rw [h0, LinearMap.zero_apply]

/-- The sign rule `σ = ±1` makes `σ` nonzero (so `B x x ≠ 0 ↔ σ * B x x ≠ 0` by
`mul_ne_zero`); the rule is NOT needed for the implication above. -/
theorem sign_ne_zero {σ : ℚ} (hsign : σ = 1 ∨ σ = -1) : σ ≠ 0 := by
  rintro rfl
  rcases hsign with h | h <;> norm_num at h

/-- The indefinite form of signature `(1,1)`: `exB x y = x₀ y₀ − x₁ y₁`. -/
def exB : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.mk₂' (fun x y => x 0 * y 0 - x 1 * y 1)
    (by intro a b c; simp only [Pi.add_apply]; ring)
    (by intro r a c; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (by intro a b c; simp only [Pi.add_apply]; ring)
    (by intro r a c; simp only [Pi.smul_apply, smul_eq_mul]; ring)

theorem exB_apply (x y : Fin 2 → ℚ) : exB x y = x 0 * y 0 - x 1 * y 1 := rfl

/-- Signature `(1,1)`: the standard basis is orthogonal with signs `+1`, `−1`. -/
theorem exB_signature :
    exB (![1, 0]) (![1, 0]) = 1 ∧ exB (![0, 1]) (![0, 1]) = -1 ∧ exB (![1, 0]) (![0, 1]) = 0 := by
  norm_num [exB_apply]

/-- The isotropic vector `(1, 1)` is nonzero. -/
theorem exv_ne_zero : (![1, 1] : Fin 2 → ℚ) ≠ 0 := by
  intro h
  have h0 : (1 : ℚ) = 0 := congrFun h 0
  exact one_ne_zero h0

/-- FAILURE for indefinite forms: a nonzero vector with `B x x = 0`. -/
theorem exB_self : exB (![1, 1] : Fin 2 → ℚ) (![1, 1]) = 0 := by
  norm_num [exB_apply]

/-- Hence NO sign `σ` makes `σ • exB` positive definite on `E`: the hypothesis `hdef` is
essential in `definite_self_pairing_ne_zero`. -/
theorem exB_indefinite (σ : ℚ) : ¬ ∀ x : Fin 2 → ℚ, x ≠ 0 → 0 < σ * exB x x := by
  intro h
  have h0 := h ![1, 1] exv_ne_zero
  rw [exB_self, mul_zero] at h0
  exact lt_irrefl 0 h0

end Definite

/-! ### (4) The radical dichotomy (W20 §6, abstract) -/

section Radical

variable {C : Type*} [AddCommGroup C] [Module ℚ C]

/-- (4) The radical of the range of `T` for a family `G` of functionals: the classes of the
range (`R = LinearMap.range T`) that every functional of `G` (equivalently, of `span ℚ G`)
kills. -/
def GRadical (T : C →ₗ[ℚ] E) (G : Set (E →ₗ[ℚ] ℚ)) : Submodule ℚ E :=
  LinearMap.range T ⊓ (Submodule.span ℚ G).dualCoannihilator

/-- Membership, span form (the definition unfolded). -/
theorem mem_GRadical_iff_span {T : C →ₗ[ℚ] E} {G : Set (E →ₗ[ℚ] ℚ)} {u : E} :
    u ∈ GRadical T G ↔ u ∈ LinearMap.range T ∧ ∀ g ∈ Submodule.span ℚ G, g u = 0 := by
  rw [GRadical, Submodule.mem_inf, Submodule.mem_dualCoannihilator]

/-- Membership, family form: the functionals of `G` itself suffice. -/
theorem mem_GRadical_iff {T : C →ₗ[ℚ] E} {G : Set (E →ₗ[ℚ] ℚ)} {u : E} :
    u ∈ GRadical T G ↔ u ∈ LinearMap.range T ∧ ∀ g ∈ G, g u = 0 := by
  rw [mem_GRadical_iff_span]
  constructor
  · rintro ⟨hr, hall⟩ g hg
    exact hall g (Submodule.subset_span hg)
  · rintro ⟨hr, hall⟩ g hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact hall x hx
    | zero => simp
    | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]

/-- DICHOTOMY: every class of the range is either seen by a functional of `G` or lies in
the radical.  (In particular for every nonzero class; `u ≠ 0` is not needed.) -/
theorem radical_dichotomy {T : C →ₗ[ℚ] E} {G : Set (E →ₗ[ℚ] ℚ)} {u : E}
    (hu : u ∈ LinearMap.range T) :
    (∃ g ∈ G, g u ≠ 0) ∨ u ∈ GRadical T G := by
  by_cases h : ∃ g ∈ G, g u ≠ 0
  · exact Or.inl h
  · apply Or.inr
    rw [mem_GRadical_iff]
    refine ⟨hu, fun g hg => ?_⟩
    by_contra hgu
    exact h ⟨g, hg, hgu⟩

/-- The radical is trivial exactly when `G` separates the nonzero classes of the range. -/
theorem radical_eq_bot_iff {T : C →ₗ[ℚ] E} {G : Set (E →ₗ[ℚ] ℚ)} :
    GRadical T G = ⊥ ↔ ∀ u ∈ LinearMap.range T, u ≠ 0 → ∃ g ∈ G, g u ≠ 0 := by
  constructor
  · intro h u hu hne
    obtain ⟨g, hg, hgu⟩ | hru := radical_dichotomy hu
    · exact ⟨g, hg, hgu⟩
    · rw [h] at hru
      exact absurd (Submodule.mem_bot.1 hru) hne
  · intro hsep
    rw [Submodule.eq_bot_iff]
    intro u hu
    obtain ⟨hr, hk⟩ := mem_GRadical_iff.1 hu
    by_contra hne
    obtain ⟨g, hg, hgu⟩ := hsep u hr hne
    exact hgu (hk g hg)

end Radical

#print axioms pairLeft_apply
#print axioms type_selection
#print axioms detector_type_selection
#print axioms detector_of_mem_K_kills_H
#print axioms hodgeComponent_unique
#print axioms conductorLetter_apply
#print axioms conductor_read
#print axioms conductor_dichotomy
#print axioms conductor_dichotomy_eqOn
#print axioms conductor_read_ne_zero
#print axioms seeing_conductor_not_detector_class
#print axioms definite_self_pairing_ne_zero
#print axioms definite_functional_reads
#print axioms sign_ne_zero
#print axioms exB_apply
#print axioms exB_signature
#print axioms exv_ne_zero
#print axioms exB_self
#print axioms exB_indefinite
#print axioms mem_GRadical_iff_span
#print axioms mem_GRadical_iff
#print axioms radical_dichotomy
#print axioms radical_eq_bot_iff

end GLMUC36
