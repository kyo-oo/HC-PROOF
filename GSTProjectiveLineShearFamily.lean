import GSTProjectiveLinePrimePairTransport

/-!
# W30-SBA — THE GL₂ SHEAR FAMILY (S-B, the co-seam of THE LAST FRONTIER)

**Agent:** SB-A (the SHEAR STRIKER).  **Task ID:** W30-SBA.  **Drop:** this
file + `.NOTES.md` (the audit finding, the crown-repair list, the name
table).  Repo untouched; the orchestrator integrates.

## THE MINT

The universal shear family for the frozen seam interface
`GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport`
(`GSTProjectiveLinePrimePairTransport.lean:195-199` — a ℂ-algebra
automorphism of `MvPolynomial (Fin 2) ℂ` carrying `X₁` to the general
linear form `a·X₀ + b·X₁`):

```
theorem projectiveLineLinearTransport_universal (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a b
```

## THE (0,0) AUDIT FINDING (read this before wiring the crown)

The FROZEN universal binder `hshears : ∀ a b : ℂ,
ProjectiveLineLinearTransport a b` (the assembly crown's second binder,
`GSTProjectiveLinePrimePairTransport.lean:320`) is **UNSATISFIABLE**:
at `(a, b) = (0, 0)` the required equation reads `e X₁ = 0`, impossible
for an automorphism (`e` is injective, `X₁ ≠ 0` by the pin's
`MvPolynomial.X_ne_zero`).  §4 below mints the refutation
`not_projectiveLineLinearTransport_zero_zero`.  The classification seam
S-A already carries the correction: `ProjectiveLinePointClassified`
(`GSTProjectiveLinePrimePair.lean:244-250`) produces `(a, b)` WITH the
side condition `(a ≠ 0 ∨ b ≠ 0)` — the crown's `rcases` at
`GSTProjectiveLinePrimePairTransport.lean:322` DISCARDS it (the `_` in
`⟨a, b, _, hspan⟩`).  THE REPAIR (one line at the crown + the mechanical
binder reshaping at the 42 downstream threading sites): the binder
becomes `hshears : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) →
ProjectiveLineLinearTransport a b`, the rcases keeps the disjunct, and
the application becomes `hshears a b hab`.  THIS module's universal mint
is already in exactly that repaired shape — after the crown repair the
`hshears` binder discharges by direct application everywhere.  The full
file:line repair list is in `.NOTES.md` §THE CROWN REPAIR.

## The construction (pure algebra, zero ideal theory)

The free-algebra universal property: any function `Fin 2 → R` induces the
unique ℂ-algebra hom `MvPolynomial.aeval` (pin `Algebra_MvPolynomial_Eval.
lean:593`), with `aeval_X : aeval f (X s) = f s` (:611).  Two invertible
variable changes cover the whole `(a ≠ 0 ∨ b ≠ 0)` quadrant:

* **THE SHEAR (b ≠ 0).**  `X₀ ↦ X₀`, `X₁ ↦ a·X₀ + b·X₁` (matrix
  `[[1, a], [0, b]]`, determinant `b ≠ 0`): the substitution `shearSub`,
  with inverse `shearInvSub` (`X₀ ↦ X₀`,
  `X₁ ↦ b⁻¹·(X₁ − a·X₀)`).
* **THE SCALED SWAP (b = 0, a ≠ 0).**  The image of `X₀` must be
  independent of `a·X₀`: `X₀ ↦ X₁`, `X₁ ↦ a·X₀` (matrix `[[0, a], [1, 0]]`,
  determinant `−a ≠ 0`), with inverse `X₀ ↦ a⁻¹·X₁`, `X₁ ↦ X₀`
  (`scaleSwapInvSub`).  (NB: the transport file's docstring :186-187
  describes the b = 0 leg as "the scaling `X₀ ↦ a·X₀, `X₁ ↦ X₁`" — that
  map sends `X₁ ↦ X₁`, NOT `X₁ ↦ a·X₀`; the scaled-swap here is the
  correct b = 0 construction.)

Invertibility is certified at the HOM level, by the pin's composition law
`MvPolynomial.comp_aeval` (`φ.comp (aeval f) = aeval fun i => φ (f i)`,
:631-634) + the extensionality law `MvPolynomial.algHom_ext`
(`MvPolynomial_Basic_Algebra.lean:436-438`): each round trip is an
`AlgHom.id` because it fixes both variables, and each variable
computation is the two-term matrix algebra above (`mul_inv_cancel₀` /
`inv_mul_cancel₀` kill the coefficient, `ring` finishes).  The
automorphism is then assembled by `AlgEquiv.ofAlgHom`
(Mathlib `Mathlib/Algebra/Algebra/Equiv.lean:472-474` at the campaign pin
— takes the two `AlgHom` round-trip equalities verbatim), and the shear
equation is `aeval_X` + the substitution table — the frozen def's exact
spelling, index spellings verbatim.

Zero banned tokens; repo untouched; every receipt pinned file:line in
`.NOTES.md` (name table §PORT NOTES).
-/

set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace GSTProjectiveLineShearFamily

/-! ## §1 The four substitution tables

Each table is a `Fin 2 → ℂ[X₀, X₁]` function (the `aeval` data); the
`if` case split is discharged by `split` at the two index lemmas of each
table — no decidability-transparency demands: every case disposes through
the case hypothesis itself (`absurd rfl h` / the `Fin.val` congruence +
`omega`). -/

/-- **THE SHEAR SUBSTITUTION** (`b ≠ 0` leg): `X₀ ↦ X₀`, `X₁ ↦ a·X₀ +
b·X₁` — the else-branch is the frozen linear-form spelling verbatim. -/
def shearSub (a b : ℂ) : Fin 2 → MvPolynomial (Fin 2) ℂ :=
  fun i => if i = (⟨0, by omega⟩ : Fin 2) then
      (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ)
    else
      C a * (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ) +
        C b * (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)

/-- **THE SHEAR INVERSE SUBSTITUTION** (`b ≠ 0` leg): `X₀ ↦ X₀`,
`X₁ ↦ b⁻¹·(X₁ − a·X₀)`. -/
def shearInvSub (a b : ℂ) : Fin 2 → MvPolynomial (Fin 2) ℂ :=
  fun i => if i = (⟨0, by omega⟩ : Fin 2) then
      (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ)
    else
      C b⁻¹ * ((X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ) -
        C a * (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ))

/-- **THE SCALED-SWAP SUBSTITUTION** (`b = 0, a ≠ 0` leg): `X₀ ↦ X₁`,
`X₁ ↦ a·X₀`. -/
def scaleSwapSub (a : ℂ) : Fin 2 → MvPolynomial (Fin 2) ℂ :=
  fun i => if i = (⟨0, by omega⟩ : Fin 2) then
      (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)
    else
      C a * (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ)

/-- **THE SCALED-SWAP INVERSE SUBSTITUTION** (`b = 0, a ≠ 0` leg):
`X₀ ↦ a⁻¹·X₁`, `X₁ ↦ X₀`. -/
def scaleSwapInvSub (a : ℂ) : Fin 2 → MvPolynomial (Fin 2) ℂ :=
  fun i => if i = (⟨0, by omega⟩ : Fin 2) then
      C a⁻¹ * (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)
    else
      (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ)

/-! ### The index lemmas (the tables read out at the two spellings) -/

theorem shearSub_zero (a b : ℂ) :
    shearSub a b (⟨0, by omega⟩ : Fin 2) =
      (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ) := by
  simp only [shearSub]
  split
  · rfl
  · next h => exact absurd True.intro h

theorem shearSub_one (a b : ℂ) :
    shearSub a b (⟨1, by omega⟩ : Fin 2) =
      C a * (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ) +
        C b * (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ) := by
  simp only [shearSub]
  split
  · next h =>
      exfalso
      have hv : (1 : ℕ) = 0 := congrArg Fin.val h
      omega
  · rfl

theorem shearInvSub_zero (a b : ℂ) :
    shearInvSub a b (⟨0, by omega⟩ : Fin 2) =
      (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ) := by
  simp only [shearInvSub]
  split
  · rfl
  · next h => exact absurd True.intro h

theorem shearInvSub_one (a b : ℂ) :
    shearInvSub a b (⟨1, by omega⟩ : Fin 2) =
      C b⁻¹ * ((X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ) -
        C a * (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ)) := by
  simp only [shearInvSub]
  split
  · next h =>
      exfalso
      have hv : (1 : ℕ) = 0 := congrArg Fin.val h
      omega
  · rfl

theorem scaleSwapSub_zero (a : ℂ) :
    scaleSwapSub a (⟨0, by omega⟩ : Fin 2) =
      (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ) := by
  simp only [scaleSwapSub]
  split
  · rfl
  · next h => exact absurd True.intro h

theorem scaleSwapSub_one (a : ℂ) :
    scaleSwapSub a (⟨1, by omega⟩ : Fin 2) =
      C a * (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ) := by
  simp only [scaleSwapSub]
  split
  · next h =>
      exfalso
      have hv : (1 : ℕ) = 0 := congrArg Fin.val h
      omega
  · rfl

theorem scaleSwapInvSub_zero (a : ℂ) :
    scaleSwapInvSub a (⟨0, by omega⟩ : Fin 2) =
      C a⁻¹ * (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ) := by
  simp only [scaleSwapInvSub]
  split
  · rfl
  · next h => exact absurd True.intro h

theorem scaleSwapInvSub_one (a : ℂ) :
    scaleSwapInvSub a (⟨1, by omega⟩ : Fin 2) =
      (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ) := by
  simp only [scaleSwapInvSub]
  split
  · next h =>
      exfalso
      have hv : (1 : ℕ) = 0 := congrArg Fin.val h
      omega
  · rfl

/-! ## §2 The four ℂ-algebra homomorphisms (the `aeval` of each table) -/

def shearAlgHom (a b : ℂ) :
    (MvPolynomial (Fin 2) ℂ) →ₐ[ℂ] (MvPolynomial (Fin 2) ℂ) :=
  MvPolynomial.aeval (shearSub a b)

def shearInvAlgHom (a b : ℂ) :
    (MvPolynomial (Fin 2) ℂ) →ₐ[ℂ] (MvPolynomial (Fin 2) ℂ) :=
  MvPolynomial.aeval (shearInvSub a b)

def scaleSwapAlgHom (a : ℂ) :
    (MvPolynomial (Fin 2) ℂ) →ₐ[ℂ] (MvPolynomial (Fin 2) ℂ) :=
  MvPolynomial.aeval (scaleSwapSub a)

def scaleSwapInvAlgHom (a : ℂ) :
    (MvPolynomial (Fin 2) ℂ) →ₐ[ℂ] (MvPolynomial (Fin 2) ℂ) :=
  MvPolynomial.aeval (scaleSwapInvSub a)

/-! ## §3 The shear case (`b ≠ 0`): the two round trips and the equiv -/

/-- **THE FIRST ROUND TRIP** (`b ≠ 0`): the inverse hom fixes every
variable, hence is the identity on the free algebra. -/
theorem shearInv_shearSub (a b : ℂ) (hb : b ≠ 0) (i : Fin 2) :
    shearInvAlgHom a b (shearSub a b i) = (X i : MvPolynomial (Fin 2) ℂ) := by
  by_cases hi : i = (⟨0, by omega⟩ : Fin 2)
  · rw [hi, shearSub_zero]
    simp only [shearInvAlgHom, MvPolynomial.aeval_X, shearInvSub_zero]
  · have hlt : i.val < 2 := i.isLt
    have hiv0 : i.val ≠ 0 := by
      intro h0
      exact hi (Fin.val_injective (show i.val = (⟨0, by omega⟩ : Fin 2).val from h0))
    have h1 : i.val = 1 := by omega
    have hi1 : i = (⟨1, by omega⟩ : Fin 2) :=
      Fin.val_injective (show i.val = (⟨1, by omega⟩ : Fin 2).val from h1)
    rw [hi1, shearSub_one, map_add, map_mul, map_mul]
    simp only [shearInvAlgHom, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, shearInvSub_zero, shearInvSub_one]
    rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hb,
      MvPolynomial.C_1, one_mul]
    ring

/-- **THE SECOND ROUND TRIP** (`b ≠ 0`). -/
theorem shear_shearInvSub (a b : ℂ) (hb : b ≠ 0) (i : Fin 2) :
    shearAlgHom a b (shearInvSub a b i) = (X i : MvPolynomial (Fin 2) ℂ) := by
  by_cases hi : i = (⟨0, by omega⟩ : Fin 2)
  · rw [hi, shearInvSub_zero]
    simp only [shearAlgHom, MvPolynomial.aeval_X, shearSub_zero]
  · have hlt : i.val < 2 := i.isLt
    have hiv0 : i.val ≠ 0 := by
      intro h0
      exact hi (Fin.val_injective (show i.val = (⟨0, by omega⟩ : Fin 2).val from h0))
    have h1 : i.val = 1 := by omega
    have hi1 : i = (⟨1, by omega⟩ : Fin 2) :=
      Fin.val_injective (show i.val = (⟨1, by omega⟩ : Fin 2).val from h1)
    rw [hi1, shearInvSub_one, map_mul, map_sub, map_mul]
    simp only [shearAlgHom, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, shearSub_zero, shearSub_one]
    have hring : C a * (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ) +
          C b * (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ) -
          C a * (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ) =
        C b * (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ) := by
      ring
    rw [hring, ← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hb,
      MvPolynomial.C_1, one_mul]

/-- **THE FIRST HOM-LEVEL COMPOSITION LAW** (`b ≠ 0`), via the pin's
`comp_aeval` + `algHom_ext`: the round trip is the identity hom. -/
theorem shear_comp_shearInv (a b : ℂ) (hb : b ≠ 0) :
    (shearAlgHom a b).comp (shearInvAlgHom a b) =
      AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
  show (shearAlgHom a b).comp (MvPolynomial.aeval (shearInvSub a b)) = _
  rw [MvPolynomial.comp_aeval]
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [MvPolynomial.aeval_X, AlgHom.id_apply]
  exact shear_shearInvSub a b hb i

/-- **THE SECOND HOM-LEVEL COMPOSITION LAW** (`b ≠ 0`). -/
theorem shearInv_comp_shear (a b : ℂ) (hb : b ≠ 0) :
    (shearInvAlgHom a b).comp (shearAlgHom a b) =
      AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
  show (shearInvAlgHom a b).comp (MvPolynomial.aeval (shearSub a b)) = _
  rw [MvPolynomial.comp_aeval]
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [MvPolynomial.aeval_X, AlgHom.id_apply]
  exact shearInv_shearSub a b hb i

/-- **THE SHEAR EQUIVALENCE** (`b ≠ 0`) — the automorphism, assembled from
the two round-trip laws by `AlgEquiv.ofAlgHom`. -/
def shearEquiv (a b : ℂ) (hb : b ≠ 0) :
    (MvPolynomial (Fin 2) ℂ) ≃ₐ[ℂ] (MvPolynomial (Fin 2) ℂ) :=
  AlgEquiv.ofAlgHom (shearAlgHom a b) (shearInvAlgHom a b)
    (shear_comp_shearInv a b hb) (shearInv_comp_shear a b hb)

/-- **THE SHEAR `X₁`-RULE** — the equivalence carries `X₁` to the frozen
linear-form spelling, verbatim (`aeval_X` + the table readout). -/
theorem shearEquiv_X_one (a b : ℂ) (hb : b ≠ 0) :
    shearEquiv a b hb ((X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)) =
      C a * (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ) +
        C b * (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ) := by
  simp only [shearEquiv, AlgEquiv.ofAlgHom_apply]
  show MvPolynomial.aeval (shearSub a b)
      ((X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)) = _
  rw [MvPolynomial.aeval_X, shearSub_one]

/-- **THE SHEAR INSTANCE** — the transport at every `(a, b)` with `b ≠ 0`. -/
theorem projectiveLineLinearTransport_of_shear (a b : ℂ) (hb : b ≠ 0) :
    GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a b := by
  refine ⟨shearEquiv a b hb, ?_⟩
  exact shearEquiv_X_one a b hb

/-! ## §4 The scaled-swap case (`b = 0, a ≠ 0`): same machine -/

theorem scaleSwapInv_scaleSwapSub (a : ℂ) (ha : a ≠ 0) (i : Fin 2) :
    scaleSwapInvAlgHom a (scaleSwapSub a i) = (X i : MvPolynomial (Fin 2) ℂ) := by
  by_cases hi : i = (⟨0, by omega⟩ : Fin 2)
  · rw [hi, scaleSwapSub_zero]
    simp only [scaleSwapInvAlgHom, MvPolynomial.aeval_X, scaleSwapInvSub_one]
  · have hlt : i.val < 2 := i.isLt
    have hiv0 : i.val ≠ 0 := by
      intro h0
      exact hi (Fin.val_injective (show i.val = (⟨0, by omega⟩ : Fin 2).val from h0))
    have h1 : i.val = 1 := by omega
    have hi1 : i = (⟨1, by omega⟩ : Fin 2) :=
      Fin.val_injective (show i.val = (⟨1, by omega⟩ : Fin 2).val from h1)
    rw [hi1, scaleSwapSub_one, map_mul]
    simp only [scaleSwapInvAlgHom, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, scaleSwapInvSub_zero]
    rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ ha,
      MvPolynomial.C_1, one_mul]

theorem scaleSwap_scaleSwapInvSub (a : ℂ) (ha : a ≠ 0) (i : Fin 2) :
    scaleSwapAlgHom a (scaleSwapInvSub a i) = (X i : MvPolynomial (Fin 2) ℂ) := by
  by_cases hi : i = (⟨0, by omega⟩ : Fin 2)
  · rw [hi, scaleSwapInvSub_zero, map_mul]
    simp only [scaleSwapAlgHom, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, scaleSwapSub_one]
    rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ ha,
      MvPolynomial.C_1, one_mul]
  · have hlt : i.val < 2 := i.isLt
    have hiv0 : i.val ≠ 0 := by
      intro h0
      exact hi (Fin.val_injective (show i.val = (⟨0, by omega⟩ : Fin 2).val from h0))
    have h1 : i.val = 1 := by omega
    have hi1 : i = (⟨1, by omega⟩ : Fin 2) :=
      Fin.val_injective (show i.val = (⟨1, by omega⟩ : Fin 2).val from h1)
    rw [hi1, scaleSwapInvSub_one]
    simp only [scaleSwapAlgHom, MvPolynomial.aeval_X, scaleSwapSub_zero]

theorem scaleSwap_comp_scaleSwapInv (a : ℂ) (ha : a ≠ 0) :
    (scaleSwapAlgHom a).comp (scaleSwapInvAlgHom a) =
      AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
  show (scaleSwapAlgHom a).comp (MvPolynomial.aeval (scaleSwapInvSub a)) = _
  rw [MvPolynomial.comp_aeval]
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [MvPolynomial.aeval_X, AlgHom.id_apply]
  exact scaleSwap_scaleSwapInvSub a ha i

theorem scaleSwapInv_comp_scaleSwap (a : ℂ) (ha : a ≠ 0) :
    (scaleSwapInvAlgHom a).comp (scaleSwapAlgHom a) =
      AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
  show (scaleSwapInvAlgHom a).comp (MvPolynomial.aeval (scaleSwapSub a)) = _
  rw [MvPolynomial.comp_aeval]
  refine MvPolynomial.algHom_ext fun i => ?_
  simp only [MvPolynomial.aeval_X, AlgHom.id_apply]
  exact scaleSwapInv_scaleSwapSub a ha i

/-- **THE SCALED-SWAP EQUIVALENCE** (`b = 0, a ≠ 0`). -/
def scaleSwapEquiv (a : ℂ) (ha : a ≠ 0) :
    (MvPolynomial (Fin 2) ℂ) ≃ₐ[ℂ] (MvPolynomial (Fin 2) ℂ) :=
  AlgEquiv.ofAlgHom (scaleSwapAlgHom a) (scaleSwapInvAlgHom a)
    (scaleSwap_comp_scaleSwapInv a ha) (scaleSwapInv_comp_scaleSwap a ha)

/-- **THE SCALED-SWAP `X₁`-RULE** — `X₁ ↦ a·X₀` (the `C 0 · X₁` summand of
the frozen spelling is killed at the final provide, `.NOTES.md` §PORT
NOTES P6). -/
theorem scaleSwapEquiv_X_one (a : ℂ) (ha : a ≠ 0) :
    scaleSwapEquiv a ha ((X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)) =
      C a * (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ) := by
  simp only [scaleSwapEquiv, AlgEquiv.ofAlgHom_apply]
  show MvPolynomial.aeval (scaleSwapSub a)
      ((X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)) = _
  rw [MvPolynomial.aeval_X, scaleSwapSub_one]

/-- **THE SCALED-SWAP INSTANCE** — the transport at every `(a, 0)` with
`a ≠ 0` (the frozen def's spelling, `C 0 · X₁` summand included). -/
theorem projectiveLineLinearTransport_of_scaleSwap (a : ℂ) (ha : a ≠ 0) :
    GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a 0 := by
  refine ⟨scaleSwapEquiv a ha, ?_⟩
  have hx : scaleSwapEquiv a ha ((X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)) =
      C a * (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ) :=
    scaleSwapEquiv_X_one a ha
  rw [hx, MvPolynomial.C_0, zero_mul, add_zero]

/-! ## §5 THE UNIVERSAL MINT and the (0,0) refutation -/

/-- **THE UNIVERSAL SHEAR FAMILY.**  For EVERY `(a, b)` with
`a ≠ 0 ∨ b ≠ 0`, a ℂ-algebra automorphism of `ℂ[X₀, X₁]` carrying `X₁` to
`a·X₀ + b·X₁`.  This is the repaired crown's `hshears` interface verbatim:
after the one-line crown repair (`.NOTES.md` §THE CROWN REPAIR), the binder
`hshears : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) → ProjectiveLineLinearTransport a b`
discharges by direct application of THIS theorem at every site. -/
theorem projectiveLineLinearTransport_universal (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0) :
    GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport a b := by
  rcases hab with ha | hb
  · by_cases hb0 : b = 0
    · subst hb0
      exact projectiveLineLinearTransport_of_scaleSwap a ha
    · exact projectiveLineLinearTransport_of_shear a b hb0
  · exact projectiveLineLinearTransport_of_shear a b hb

/-- **THE (0,0) REFUTATION — the frozen universal binder is
UNSATISFIABLE.**  No ℂ-algebra automorphism sends `X₁` to `0`: an
equivalence is injective and `X₁ ≠ 0` (the pin's `MvPolynomial.X_ne_zero`).
Hence `ProjectiveLineLinearTransport 0 0` is FALSE, and the frozen crown
binder `∀ a b : ℂ, ProjectiveLineLinearTransport a b` has no instance —
the crown repair of `.NOTES.md` §THE CROWN REPAIR is therefore FORCED, not
cosmetic. -/
theorem not_projectiveLineLinearTransport_zero_zero :
    ¬ GSTProjectiveLinePrimePairTransport.ProjectiveLineLinearTransport 0 0 := by
  rintro ⟨e, he⟩
  have h0 : e ((X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)) = 0 := by
    rw [he, MvPolynomial.C_0, zero_mul, zero_mul, add_zero]
  have hX : (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ) = 0 := by
    calc (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)
        = e.symm (e ((X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ))) :=
          (e.symm_apply_apply _).symm
      _ = e.symm 0 := by rw [h0]
      _ = 0 := map_zero _
  exact MvPolynomial.X_ne_zero (⟨1, by omega⟩ : Fin 2) hX

/-! ## §6 The receipts -/

#print axioms projectiveLineLinearTransport_universal
#print axioms not_projectiveLineLinearTransport_zero_zero

end GSTProjectiveLineShearFamily

end -- noncomputable section
