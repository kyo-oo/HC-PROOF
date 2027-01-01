/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W04)
GLMS37W04.lean — the degree acquisition law of the owner recursion (Boss's task A.4, abstract form).
Self-contained (`import Mathlib` only, v4.33.0-rc2); written WITHOUT a Lean toolchain, so never
compiled. No placeholders, no decision procedures, no new assumption.
`F` is a ℚ-vector space (cohomology of one chart), `C` the genuine cycles, `cl : C →ₗ[ℚ] F` the
cycle-class map, `B d` the bank of cycles of degree `d`, `A d := span ℚ (cl '' B d)` its bank of
classes (monotonicity is NOT assumed), `U` the Hodge subspace. A DEGREE LAW is
`∀ α ∈ U, ∃ d, α ∈ A d`: every Hodge class is a rational combination of classes of cycles of ONE
degree bank (by W03 `family_acceptance_iff_mem_span`: every detector `q` with `q α ≠ 0` then reads
a cycle of bank `d`).
* `le_of_nested`, `mem_iSup_of_nested` (helpers): nested banks ⇒ the supremum is the union.
* `degreeLaw_iff_hodge` (a1, nested); `degreeLaw_le_iSup` (a2, no nestedness).
* `degreeLaw_exists_imp_hodge` (no hypothesis); `iSup_span_eq_range_of_cover`,
  `span_nested_of_nested`, `degreeLaw_exists_iff_hodge_of_cover` (b): cover + nested ⇔ Hodge slice.
* `not_le_iSup_iff_exists_not_mem`, `no_degreeLaw_of_unbounded` (c); `uniform_degreeLaw_of_finite`
  (e): a finitely spanned Hodge space needs ONE degree for all of its classes.
* `sqrt_square`, `exists_square_with_large_sqrt`, `exists_prime_with_large_sqrt` (d): arithmetic
  mirror of DOT's isogeny family `E × E_ℓ` (research/proof-assembly/gst-auto-runs/
  2027-01-01-0953-ist.md §4, lines 58-62: Hilbert polynomial `9t²` fixed, `deg_Hs W ≥ 6√ℓ` for
  every `q_s`-visible curve `W`; DOT's paper-level facts, quoted, not re-proved here).
-/
import Mathlib

namespace GLMS37W04

variable {F C : Type*} [AddCommGroup F] [Module ℚ F] [AddCommGroup C] [Module ℚ C]
variable {A : ℕ → Submodule ℚ F}

/-- Step-nestedness of the bank classes propagates along `≤` of the degree index. -/
theorem le_of_nested (hnest : ∀ d, A d ≤ A (d + 1)) {i j : ℕ} (h : i ≤ j) : A i ≤ A j := by
  induction j with
  | zero =>
    have h0 : i = 0 := by omega
    subst h0
    exact le_rfl
  | succ j ih =>
    by_cases hij : i = j + 1
    · subst hij
      exact le_rfl
    · exact le_trans (ih (by omega)) (hnest j)

/-- **Helper.** If the bank classes are nested, the supremum `⨆ d, A d` is their union:
a member already lies in one bank. -/
theorem mem_iSup_of_nested (hnest : ∀ d, A d ≤ A (d + 1)) {x : F} (hx : x ∈ ⨆ d, A d) :
    ∃ d, x ∈ A d := by
  have hdir : Directed (· ≤ ·) A := fun i j =>
    ⟨max i j, le_of_nested hnest (le_max_left i j), le_of_nested hnest (le_max_right i j)⟩
  exact (Submodule.mem_iSup_of_directed A hdir).mp hx

/-- **(a1)** With nested banks, the degree law is equivalent to `U ≤ ⨆ d, A d`. -/
theorem degreeLaw_iff_hodge (hnest : ∀ d, A d ≤ A (d + 1)) (U : Submodule ℚ F) :
    (∀ α : F, α ∈ U → ∃ d, α ∈ A d) ↔ U ≤ ⨆ d, A d := by
  constructor
  · intro hlaw α hα
    obtain ⟨d, hd⟩ := hlaw α hα
    exact le_iSup (fun d => A d) d hd
  · intro hsup α hα
    exact mem_iSup_of_nested hnest (hsup hα)

/-- **(a2)** Without nestedness only this direction survives: a member of `⨆ d, A d` is a finite
combination of members of DIFFERENT banks and need not lie in any single bank. -/
theorem degreeLaw_le_iSup (U : Submodule ℚ F) (hlaw : ∀ α : F, α ∈ U → ∃ d, α ∈ A d) :
    U ≤ ⨆ d, A d := by
  intro α hα
  obtain ⟨d, hd⟩ := hlaw α hα
  exact le_iSup (fun d => A d) d hd

/-- **HODGE-STRENGTH, hypothesis-free.** Every bank of classes lies in `range cl`, so a degree law
forces the Hodge slice `U ≤ LinearMap.range cl`, whatever the banks are. -/
theorem degreeLaw_exists_imp_hodge (cl : C →ₗ[ℚ] F) (B : ℕ → Set C) (U : Submodule ℚ F)
    (hlaw : ∀ α : F, α ∈ U → ∃ d, α ∈ Submodule.span ℚ (cl '' B d)) :
    U ≤ LinearMap.range cl := by
  intro α hα
  obtain ⟨d, hd⟩ := hlaw α hα
  refine Submodule.span_le.mpr ?_ hd
  rintro x ⟨c, hc, rfl⟩
  exact LinearMap.mem_range.mpr ⟨c, rfl⟩

/-- If every genuine cycle lies in some bank, the graded union of banks of classes is the whole
range of `cl` (the content of W03 `iSup_span_eq_range_of_cover`, re-proved self-contained). -/
theorem iSup_span_eq_range_of_cover (cl : C →ₗ[ℚ] F) (B : ℕ → Set C)
    (hcov : ∀ c : C, ∃ d, c ∈ B d) :
    (⨆ d, Submodule.span ℚ (cl '' B d)) = LinearMap.range cl := by
  apply le_antisymm
  · apply iSup_le
    intro d
    apply Submodule.span_le.mpr
    rintro x ⟨c, hc, rfl⟩
    exact LinearMap.mem_range.mpr ⟨c, rfl⟩
  · intro x hx
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hx
    obtain ⟨d, hd⟩ := hcov c
    exact le_iSup (fun d => Submodule.span ℚ (cl '' B d)) d (Submodule.subset_span ⟨c, hd, rfl⟩)

/-- Nested banks of cycles give nested banks of classes. -/
theorem span_nested_of_nested (cl : C →ₗ[ℚ] F) {B : ℕ → Set C} (hnest : ∀ d, B d ⊆ B (d + 1))
    (d : ℕ) : Submodule.span ℚ (cl '' B d) ≤ Submodule.span ℚ (cl '' B (d + 1)) :=
  Submodule.span_mono fun x hx => by
    obtain ⟨c, hc, rfl⟩ := hx
    exact ⟨c, hnest d hc, rfl⟩

/-- **(b) MAIN.** Under the cover hypothesis and nestedness, a degree law for all Hodge classes
is EQUIVALENT to the Hodge slice `U ≤ LinearMap.range cl` (abstract `ChartHodgeStatement`). -/
theorem degreeLaw_exists_iff_hodge_of_cover (cl : C →ₗ[ℚ] F) (B : ℕ → Set C)
    (U : Submodule ℚ F) (hcov : ∀ c : C, ∃ d, c ∈ B d) (hnest : ∀ d, B d ⊆ B (d + 1)) :
    (∀ α : F, α ∈ U → ∃ d, α ∈ Submodule.span ℚ (cl '' B d)) ↔ U ≤ LinearMap.range cl := by
  rw [← iSup_span_eq_range_of_cover cl B hcov]
  exact degreeLaw_iff_hodge (A := fun d => Submodule.span ℚ (cl '' B d))
    (fun d => span_nested_of_nested cl hnest d) U

/-- **(c)** Under nestedness the Hodge slice fails exactly through one Hodge class outside
every bank (`←` needs no nestedness: every bank lies in the supremum). -/
theorem not_le_iSup_iff_exists_not_mem (hnest : ∀ d, A d ≤ A (d + 1)) (U : Submodule ℚ F) :
    (∃ α : F, α ∈ U ∧ ∀ d, α ∉ A d) ↔ ¬ U ≤ ⨆ d, A d := by
  constructor
  · rintro ⟨α, hαU, hα⟩ hsup
    obtain ⟨d, hd⟩ := mem_iSup_of_nested hnest (hsup hαU)
    exact hα d hd
  · intro hnsup
    by_contra hcon
    apply hnsup
    intro α hαU
    by_contra hα
    exact hcon ⟨α, hαU, fun d hd => hα (le_iSup (fun d => A d) d hd)⟩

/-- A Hodge class outside every bank kills the degree law (no nestedness needed). -/
theorem no_degreeLaw_of_unbounded (U : Submodule ℚ F)
    (hbad : ∃ α : F, α ∈ U ∧ ∀ d, α ∉ A d) : ¬ (∀ α : F, α ∈ U → ∃ d, α ∈ A d) := by
  obtain ⟨α, hαU, hα⟩ := hbad
  intro hlaw
  obtain ⟨d, hd⟩ := hlaw α hαU
  exact hα d hd

/-- **(e)** If the Hodge space is spanned by finitely many classes `v : Fin n → F`, nested banks
allow ONE degree serving all of it: the per-class law is a law in the datum alone. -/
theorem uniform_degreeLaw_of_finite (hnest : ∀ d, A d ≤ A (d + 1)) (U : Submodule ℚ F)
    (n : ℕ) (v : Fin n → F) (hvU : ∀ i, v i ∈ U) (hsp : U ≤ Submodule.span ℚ (Set.range v))
    (hlaw : ∀ α : F, α ∈ U → ∃ d, α ∈ A d) : ∃ d, U ≤ A d := by
  have hv : ∀ i : Fin n, ∃ d, v i ∈ A d := fun i => hlaw (v i) (hvU i)
  choose f hf using hv
  refine ⟨Finset.sup Finset.univ f, fun α hα => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hsp hα)
  rw [← hc]
  refine Submodule.sum_mem _ fun i _ => ?_
  exact le_of_nested hnest (Finset.le_sup (Finset.mem_univ i)) (Submodule.smul_mem _ _ (hf i))

/-- **(d)** Arithmetic mirror of DOT's isogeny family: the perfect square `(K+1)²`. -/
theorem sqrt_square (K : ℕ) : Nat.sqrt ((K + 1) * (K + 1)) = K + 1 := Nat.sqrt_eq (K + 1)

theorem exists_square_with_large_sqrt (K : ℕ) : ∃ ℓ : ℕ, 6 * Nat.sqrt ℓ > K := by
  refine ⟨(K + 1) * (K + 1), ?_⟩
  rw [sqrt_square]
  omega

/-- DOT uses primes `ℓ`: a prime `ℓ ≥ (K+1)²` has `6√ℓ > K`. -/
theorem exists_prime_with_large_sqrt (K : ℕ) : ∃ ℓ : ℕ, Nat.Prime ℓ ∧ 6 * Nat.sqrt ℓ > K := by
  obtain ⟨ℓ, hℓ, hp⟩ := Nat.exists_infinite_primes ((K + 1) * (K + 1))
  refine ⟨ℓ, hp, ?_⟩
  have hs : K + 1 ≤ Nat.sqrt ℓ := Nat.le_sqrt.mpr hℓ
  omega

#print axioms le_of_nested
#print axioms mem_iSup_of_nested
#print axioms degreeLaw_iff_hodge
#print axioms degreeLaw_le_iSup
#print axioms degreeLaw_exists_imp_hodge
#print axioms iSup_span_eq_range_of_cover
#print axioms span_nested_of_nested
#print axioms degreeLaw_exists_iff_hodge_of_cover
#print axioms not_le_iSup_iff_exists_not_mem
#print axioms no_degreeLaw_of_unbounded
#print axioms uniform_degreeLaw_of_finite
#print axioms sqrt_square
#print axioms exists_square_with_large_sqrt
#print axioms exists_prime_with_large_sqrt

end GLMS37W04
