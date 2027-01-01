/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W18)
GLMS37W18.lean — complementary pairing probes: definiteness, nondegeneracy, Gram duality
(Boss's task C.18, abstract form).  `import Mathlib` only (Mathlib v4.33.0-rc2), no
repository import.  Written in a sandbox WITHOUT a Lean toolchain: never compiled.
Label: ABSTRACT-LEAN-UNCHECKED.  No placeholders, no decision procedures, no new axiom.

Abstract content.  `F` is a ℚ-vector space with a curried pairing `B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ`
(linear in each slot; symmetry is never assumed) — the abstract shape of the cup-product
pairing read on one rational cohomology group.  (a) `probe_of_definite`: a definite pairing
makes every nonzero `u` its own probe.  (b) `probe_of_nondegenerate`: a nondegenerate
pairing gives a probe for every nonzero `u`, and only a nondegenerate pairing does.
(c) `gram_probe`: for `v : Fin k → F` with invertible Gram matrix (any `k`), `x ↦ (B x (v i))_i`
is injective on `span ℚ (range v)`.  (d) `probe_is_detector`: a pairing probe is a detector.
`degenerate_zero_form` witnesses the gap.  Nothing is claimed about the repository's
`licensed` operators or about Hodge theory (see the report).
-/
import Mathlib

namespace GLMS37W18

variable {F : Type*} [AddCommGroup F] [Module ℚ F]

/-- Definite (Hodge sign absorbed): every nonzero vector has nonzero self-pairing. -/
def PairingDefinite (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) : Prop := ∀ v : F, v ≠ 0 → B v v ≠ 0

/-- Positive definite over ℚ (the sign-twisted Hodge–Riemann form). -/
def PairingPositive (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) : Prop := ∀ v : F, v ≠ 0 → 0 < B v v

/-- Nondegenerate: the left radical `{u | ∀ w, B u w = 0}` is trivial. -/
def PairingNondegenerate (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) : Prop :=
  ∀ v : F, (∀ w : F, B v w = 0) → v = 0

/-- Gram matrix of a finite family: `gram B v i j = B (v i) (v j)`. -/
def gram (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) {k : ℕ} (v : Fin k → F) : Matrix (Fin k) (Fin k) ℚ :=
  Matrix.of fun i j => B (v i) (v j)

/-- (a) A definite pairing makes every nonzero `u` its own probe. -/
theorem probe_of_definite (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) (hdef : PairingDefinite B) {u : F}
    (hu : u ≠ 0) : B u u ≠ 0 :=
  hdef u hu

/-- (a) Over ℚ the Hodge sign is absorbed: the probe is strictly positive. -/
theorem probe_of_positive (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) (hpos : PairingPositive B) {u : F}
    (hu : u ≠ 0) : 0 < B u u :=
  hpos u hu

theorem PairingPositive.definite {B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ} (hpos : PairingPositive B) :
    PairingDefinite B :=
  fun v hv => (hpos v hv).ne'

/-- (b) A nondegenerate pairing gives SOME probe `w` for every nonzero `u`. -/
theorem probe_of_nondegenerate (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) (hnd : PairingNondegenerate B) {u : F}
    (hu : u ≠ 0) : ∃ w : F, B u w ≠ 0 := by
  by_contra h
  apply hu
  refine hnd u fun w => ?_
  by_contra hne
  exact h ⟨w, hne⟩

/-- Nondegeneracy is EXACTLY "every nonzero vector has a pairing probe". -/
theorem nondegenerate_iff_forall_probe (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) :
    PairingNondegenerate B ↔ ∀ u : F, u ≠ 0 → ∃ w : F, B u w ≠ 0 := by
  constructor
  · exact fun hnd u hu => probe_of_nondegenerate B hnd hu
  · intro h u hw
    by_contra h0
    obtain ⟨w, hw'⟩ := h u h0
    exact hw' (hw w)

/-- Pairing a combination against `v i` is the `i`-th entry of `c ᵥ* gram B v`. -/
theorem pair_eq_vecMul_gram (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) {k : ℕ} (v : Fin k → F)
    (c : Fin k → ℚ) (i : Fin k) :
    B (∑ j, c j • v j) (v i) = Matrix.vecMul c (gram B v) i := by
  rw [map_sum, Finset.sum_apply]
  show (∑ j, B (c j • v j) (v i)) = (∑ j, c j * B (v j) (v i))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Invertible Gram matrix: a combination pairing trivially against every `v i`
has zero coefficient vector (`gramᵀ *ᵥ c = c ᵥ* gram = 0` forces `c = 0`). -/
theorem coeff_eq_zero_of_orthogonal (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) {k : ℕ} (v : Fin k → F)
    (hdet : (gram B v).det ≠ 0) (c : Fin k → ℚ) {u : F} (hc : ∑ j, c j • v j = u)
    (horth : ∀ i, B u (v i) = 0) : c = 0 := by
  have hvec : Matrix.vecMul c (gram B v) = 0 := by
    funext i
    show Matrix.vecMul c (gram B v) i = (0 : ℚ)
    rw [pair_eq_vecMul_gram B v c i, hc]
    exact horth i
  have hunit : IsUnit (Matrix.transpose (gram B v)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, isUnit_iff_ne_zero]
    exact hdet
  have hz : Matrix.mulVec (Matrix.transpose (gram B v)) c = 0 := by
    rw [Matrix.mulVec_transpose]
    exact hvec
  have h0 : Matrix.mulVec (Matrix.transpose (gram B v)) c
      = Matrix.mulVec (Matrix.transpose (gram B v)) 0 := by
    rw [hz, Matrix.mulVec_zero]
  exact (Matrix.mulVec_injective_iff_isUnit.mpr hunit) h0

/-- (c) Gram-dual probe: if the Gram matrix of `v` is invertible, the linear read
`L : F →ₗ[ℚ] (Fin k → ℚ)`, `L x = fun i => B x (v i)`, is injective on `span ℚ (range v)`. -/
theorem gram_probe (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) {k : ℕ} (v : Fin k → F)
    (hdet : (gram B v).det ≠ 0) {u : F} (hu : u ∈ Submodule.span ℚ (Set.range v))
    (horth : ∀ i, B u (v i) = 0) : u = 0 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hu
  have hc0 : c = 0 := coeff_eq_zero_of_orthogonal B v hdet c hc horth
  subst hc0
  rw [← hc]
  simp

/-- Invertible Gram matrix forces independence: that hypothesis is implied. -/
theorem linearIndependent_of_gram (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) {k : ℕ} (v : Fin k → F)
    (hdet : (gram B v).det ≠ 0) : LinearIndependent ℚ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hg0 : g = 0 := coeff_eq_zero_of_orthogonal B v hdet g hg (fun _ => by simp)
  subst hg0
  rfl

/-- (c) Every nonzero element of the span is read by one probe `B · (v i)`
(the Gram-dual basis, existence form). -/
theorem exists_basis_probe (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) {k : ℕ} (v : Fin k → F)
    (hdet : (gram B v).det ≠ 0) {u : F} (hu : u ∈ Submodule.span ℚ (Set.range v))
    (hne : u ≠ 0) : ∃ i, B u (v i) ≠ 0 := by
  by_contra h
  apply hne
  refine gram_probe B v hdet hu fun i => ?_
  by_contra hi
  exact h ⟨i, hi⟩

/-- (d) A pairing probe IS a detector: the curried section `B u : F →ₗ[ℚ] ℚ` is a linear
functional reading `u`. -/
theorem probe_is_detector (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) (hdef : PairingDefinite B) {u : F}
    (hu : u ≠ 0) : (B u) u ≠ 0 :=
  probe_of_definite B hdef hu

/-- (d) The same on any submodule `U` (e.g. the Hodge subspace): `(B u) ∘ U.subtype`
reads `⟨u, _⟩ : U`. -/
theorem probe_is_detector_on (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) (hdef : PairingDefinite B)
    (U : Submodule ℚ F) {u : F} (hu : u ≠ 0) (hU : u ∈ U) :
    ((B u).comp U.subtype) ⟨u, hU⟩ ≠ 0 := by
  show (B u) u ≠ 0
  exact probe_of_definite B hdef hu

/-- Under nondegeneracy alone the reading functional is the transposed section `x ↦ B x w`
of a probe `w`. -/
theorem detector_of_nondegenerate (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) (hnd : PairingNondegenerate B)
    {u : F} (hu : u ≠ 0) : ∃ q : F →ₗ[ℚ] ℚ, q u ≠ 0 := by
  obtain ⟨w, hw⟩ := probe_of_nondegenerate B hnd hu
  refine ⟨(LinearMap.applyₗ (R := ℚ) (M := F) (M₂ := F →ₗ[ℚ] ℚ) w).comp B, ?_⟩
  show B u w ≠ 0
  exact hw

/-- Acceptance-target shape: for a linear read `T` (the cycle-class map) and an element `Z`
with nonzero class, the pairing functional `B (T Z)` reads `Z` (`q (T Z) ≠ 0`). -/
theorem pairing_probe_reads_genuine_cycle (B : F →ₗ[ℚ] F →ₗ[ℚ] ℚ) (hdef : PairingDefinite B)
    {G : Type*} [AddCommGroup G] [Module ℚ G] (T : G →ₗ[ℚ] F) {Z : G} (hZ : T Z ≠ 0) :
    (B (T Z)) (T Z) ≠ 0 :=
  probe_of_definite B hdef hZ

/-- The gap: a degenerate pairing has a nonzero element with NO pairing probe at all. -/
theorem degenerate_zero_form :
    ∃ u : ℚ, u ≠ 0 ∧ ∀ w : ℚ, (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) u w = 0 :=
  ⟨1, one_ne_zero, fun _ => rfl⟩

theorem zero_form_not_nondegenerate : ¬ PairingNondegenerate (0 : ℚ →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ) :=
  fun h => one_ne_zero (h 1 fun _ => rfl)

#print axioms probe_of_definite
#print axioms probe_of_positive
#print axioms PairingPositive.definite
#print axioms probe_of_nondegenerate
#print axioms nondegenerate_iff_forall_probe
#print axioms pair_eq_vecMul_gram
#print axioms coeff_eq_zero_of_orthogonal
#print axioms gram_probe
#print axioms linearIndependent_of_gram
#print axioms exists_basis_probe
#print axioms probe_is_detector
#print axioms probe_is_detector_on
#print axioms detector_of_nondegenerate
#print axioms pairing_probe_reads_genuine_cycle
#print axioms degenerate_zero_form
#print axioms zero_form_not_nondegenerate

end GLMS37W18
