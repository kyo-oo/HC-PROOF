/-
GLMJanW16.lean — GLM-PROPOSED, unchecked (January closure, Wave 1, worker 6 — the adversarial seat).

NO LEAN RUN WAS PERFORMED ON THIS FILE (the worker was not permitted to run lake/lean). Every
declaration below is GLM-PROPOSED; none is a statement of the owner. The file contains no proof
placeholder, no kernel-bridging tactic, no `native_decide`, no new axiom and no redefined target.

§A is Mathlib-only (§A3 uses `GLMSingleWord`, itself Mathlib-only and kernel-checked).
§B is typed against the repository's actual definitions.

What the file proves.

§A1 / §B1  CONSTANT GEOMETRY, DIFFERENT CLASS MAPS. On one fixed cycle carrier (§A1) or one fixed
           world `V` with its native pulse set (§B1), the zero class map never reads nonzero
           (`not_read_zero`, `accept_zeroCycleClassData`) while a class map `Z ↦ λ Z • α` does
           (`read_smulRight`, `hitDatum_accept`). The records `zeroCycleClassData H` and
           `hitDatum V H p _` share the analytification and the Hodge bigrading
           (`constant_geometry_model`), so the ticket `α` and the reading `q` are the same data at
           both; only the class map differs and the acceptance predicate flips. The candidate's
           three source lemmas (`CandidateSource`) hold at BOTH records because their statement
           never mentions a record (`candidateSource_record_blind`,
           `candidate_source_without_target`).

§A2       SEVEN RETURNS. With `0 < m`, the exact jets force `f*g` to read `(0,0,1)` on the marks
           (`interaction_reads`), so the interaction is nonzero and every return returns at the
           center; two returns annihilate each other only if `(2 : K) = 0`. The two cases where
           the interaction does NOT occur are isolated: `m = 0` (every jet condition is vacuous,
           `jets_vacuous_order_zero`, `interaction_can_vanish_order_zero`) and `(14 : K) = 0`
           (`sevenReturn_zero_forces_14_eq_zero`).

§A3       THE WITNESS WORLD. Products of licensed words are licensed words (`word_mul`); the
           `q`-silent plane of `GLMSingleWord.Wit` is invariant under every product of licensed
           words (`silent_under_products`); a fresh pulse IS seen by `q`
           (`witness_target_true`); the product of the two letters is zero
           (`letters_product_zero`).

§B2       LABEL/ADDRESS. `GSTGeometricTargetSpaceExtension.GeometricTargetExtension` admits a term
           whose single hole is nonzero, whose carrier label is a genuine codimension-`p` point,
           and whose address is idle (`idleAddressExtension`); its birth under the owner's program
           is zero at every fold (`idleAddressExtension_birth`) and it violates the semantic
           carrier–address law (`idleAddressExtension_violates`).
-/
import Mathlib
import GSTNativeCenteredPatchBirth
import GSTNativeWaveIIExteriorBirth
import GSTNativeActualQFSL
import GSTClassicalHodgeStage2GSemanticRigidity
import GSTClassicalHodgeGeometricCycleClassSpine
import GSTPositiveDimensionalLiveCoreKit
import GSTGeometricTargetSpaceExtension
import GSTPersistentDFoldGraph
import GLMSingleWord

open scoped BigOperators

namespace GLMJanW16

/-! ## §A1 The abstract split (Mathlib only) -/

/-- `Read q cl` : some cycle on the carrier has a nonzero `q`-read of its class. -/
def Read {C W : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup W] [Module ℚ W]
    (q : W →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] W) : Prop :=
  ∃ Z : C, q (cl Z) ≠ 0

theorem read_iff {C W : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup W] [Module ℚ W]
    (q : W →ₗ[ℚ] ℚ) (cl : C →ₗ[ℚ] W) : Read q cl ↔ ∃ Z : C, q (cl Z) ≠ 0 := Iff.rfl

/-- The zero class map never reads nonzero: the acceptance predicate is FALSE at the zero
record for EVERY reading `q`. -/
theorem not_read_zero {C W : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup W] [Module ℚ W]
    (q : W →ₗ[ℚ] ℚ) : ¬ Read q (0 : C →ₗ[ℚ] W) := by
  rintro ⟨Z, hZ⟩
  apply hZ
  simp

/-- Every nonzero vector is seen by some rational functional (the owner's `separating_read`
argument at `W = ⊥`). -/
theorem exists_functional_ne_zero {M : Type*} [AddCommGroup M] [Module ℚ M] (x : M) (hx : x ≠ 0) :
    ∃ f : M →ₗ[ℚ] ℚ, f x ≠ 0 := by
  let Q := M ⧸ (⊥ : Submodule ℚ M)
  let z : Q := Submodule.Quotient.mk x
  have hz : z ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero (⊥ : Submodule ℚ M)).mp h)
  let b := Module.Free.chooseBasis ℚ Q
  have hr : b.repr z ≠ 0 := fun h => hz (b.repr.injective (by simpa using h))
  have hs : (b.repr z).support.Nonempty := Finsupp.support_nonempty_iff.mpr hr
  let i := hs.choose
  have hi : (b.repr z) i ≠ 0 := Finsupp.mem_support_iff.mp hs.choose_spec
  let coord : Q →ₗ[ℚ] ℚ := (Finsupp.lapply i).comp b.repr.toLinearMap
  let f : M →ₗ[ℚ] ℚ := coord.comp (Submodule.mkQ ⊥)
  refine ⟨f, ?_⟩
  change coord z ≠ 0
  simpa [coord, z, i] using hi

/-- On the SAME carrier, a class map reading a seen vector `w` exists as soon as the carrier
has a nonzero cycle. -/
theorem read_smulRight {C W : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup W] [Module ℚ W]
    {Z₀ : C} (hZ : Z₀ ≠ 0) (w : W) (q : W →ₗ[ℚ] ℚ) (hq : q w ≠ 0) :
    ∃ cl : C →ₗ[ℚ] W, Read q cl := by
  obtain ⟨λ, hλ⟩ := exists_functional_ne_zero Z₀ hZ
  refine ⟨λ.smulRight w, ?_⟩
  rw [read_iff]
  refine ⟨Z₀, ?_⟩
  rw [LinearMap.smulRight_apply, map_smul, smul_eq_mul]
  exact mul_ne_zero hλ hq

/-- **THE SPLIT.** Identical carrier, identical reading, two class maps, opposite truth values. -/
theorem constant_geometry_split {C W : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup W]
    [Module ℚ W] {Z₀ : C} (hZ : Z₀ ≠ 0) (w : W) (q : W →ₗ[ℚ] ℚ) (hq : q w ≠ 0) :
    ¬ Read q (0 : C →ₗ[ℚ] W) ∧ ∃ cl : C →ₗ[ℚ] W, Read q cl :=
  ⟨not_read_zero q, read_smulRight hZ w q hq⟩

#print axioms not_read_zero
#print axioms exists_functional_ne_zero
#print axioms read_smulRight
#print axioms constant_geometry_split

/-! ## §A2 The seven returns on the three marks -/

/-- The six exact-jet memberships of `f = (1,0,1)`, `g = (0,1,1)` on the marks `L, R, C`. -/
structure MarkJets (R K : Type*) [CommRing R] [Field K] (ev : Fin 3 → R →+* K) (m : ℕ)
    (f g : R) : Prop where
  fL : f - 1 ∈ (RingHom.ker (ev 0)) ^ m
  fR : f ∈ (RingHom.ker (ev 1)) ^ m
  fC : f - 1 ∈ (RingHom.ker (ev 2)) ^ m
  gL : g ∈ (RingHom.ker (ev 0)) ^ m
  gR : g - 1 ∈ (RingHom.ker (ev 1)) ^ m
  gC : g - 1 ∈ (RingHom.ker (ev 2)) ^ m

/-- The conclusion of `GSTNativeCenteredPatchBirth.exact_interaction` implies the six jets. -/
theorem markJets_of_interaction {R K : Type*} [CommRing R] [Field K] (ev : Fin 3 → R →+* K)
    {m : ℕ} {f g : R} (h : ∀ H a b : R,
      GSTNativeCenteredPatchBirth.sectionAt H f g a b - (H + a) ∈ (RingHom.ker (ev 0)) ^ m ∧
      GSTNativeCenteredPatchBirth.sectionAt H f g a b - (H + b) ∈ (RingHom.ker (ev 1)) ^ m ∧
      GSTNativeCenteredPatchBirth.sectionAt H f g a b - (H + a + b + a * b) ∈
        (RingHom.ker (ev 2)) ^ m) :
    MarkJets R K ev m f g := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (h 0 1 0).1
    simpa [GSTNativeCenteredPatchBirth.sectionAt] using this
  · have := (h 0 1 0).2.1
    simpa [GSTNativeCenteredPatchBirth.sectionAt] using this
  · have := (h 0 1 0).2.2
    simpa [GSTNativeCenteredPatchBirth.sectionAt] using this
  · have := (h 0 0 1).1
    simpa [GSTNativeCenteredPatchBirth.sectionAt] using this
  · have := (h 0 0 1).2.1
    simpa [GSTNativeCenteredPatchBirth.sectionAt] using this
  · have := (h 0 0 1).2.2
    simpa [GSTNativeCenteredPatchBirth.sectionAt] using this

/-- Membership in a positive power of the kernel is read as zero. -/
theorem read_of_ker_pow {R K : Type*} [CommRing R] [Field K] (ev : R →+* K) {m : ℕ} (hm : 0 < m)
    {x : R} (hx : x ∈ (RingHom.ker ev) ^ m) : ev x = 0 :=
  RingHom.mem_ker.mp (Ideal.pow_le_self (by omega : m ≠ 0) hx)

/-- **The interaction is forced at the center.** With `0 < m`, `f*g` reads `(0,0,1)`. -/
theorem interaction_reads {R K : Type*} [CommRing R] [Field K] (ev : Fin 3 → R →+* K) {m : ℕ}
    (hm : 0 < m) {f g : R} (hj : MarkJets R K ev m f g) :
    ev 0 (f * g) = 0 ∧ ev 1 (f * g) = 0 ∧ ev 2 (f * g) = 1 := by
  have k0f : ev 0 (f - 1) = 0 := read_of_ker_pow (ev 0) hm hj.fL
  have k1f : ev 1 f = 0 := read_of_ker_pow (ev 1) hm hj.fR
  have k2f : ev 2 (f - 1) = 0 := read_of_ker_pow (ev 2) hm hj.fC
  have k0g : ev 0 g = 0 := read_of_ker_pow (ev 0) hm hj.gL
  have k1g : ev 1 (g - 1) = 0 := read_of_ker_pow (ev 1) hm hj.gR
  have k2g : ev 2 (g - 1) = 0 := read_of_ker_pow (ev 2) hm hj.gC
  rw [map_sub, map_one, sub_eq_zero] at k0f k2f k1g k2g
  refine ⟨?_, ?_, ?_⟩
  · rw [map_mul, k0f, k0g, mul_zero]
  · rw [map_mul, k1f, k1g, zero_mul]
  · rw [map_mul, k2f, k2g, mul_one]

/-- The interaction term is nonzero: the centered section is not the disjoint-union one. -/
theorem interaction_ne_zero {R K : Type*} [CommRing R] [Field K] (ev : Fin 3 → R →+* K) {m : ℕ}
    (hm : 0 < m) {f g : R} (hj : MarkJets R K ev m f g) : f * g ≠ 0 := by
  intro h
  have h2 := (interaction_reads ev hm hj).2.2
  rw [h, map_zero] at h2
  exact one_ne_zero h2

/-- The zeroth power of a kernel ideal is the unit ideal. -/
theorem ker_pow_zero {R K : Type*} [CommRing R] [CommRing K] (ev : R →+* K) :
    (RingHom.ker ev) ^ 0 = (⊤ : Ideal R) := by
  rw [Submodule.pow_zero, Ideal.one_eq_top]

/-- The center read of the seven-return section is `14`, whatever `H` is. -/
theorem sevenReturn_center_read {R K : Type*} [CommRing R] [Field K] (ev : Fin 3 → R →+* K)
    {f g : R} (hf : ev 2 f = 1) (hg : ev 2 g = 1) (H : R) :
    ev 2 (GSTNativeCenteredPatchBirth.sevenReturn H f g) = 14 := by
  rw [GSTNativeCenteredPatchBirth.sevenReturn_eq, map_mul, map_mul, map_natCast, hf, hg,
    mul_one, mul_one]

/-- **The seven returns all meet at the center.** The product of the `(2,1)`-return and the
`(1,2)`-return reads `4` at `C`. -/
theorem returns_meet_at_center {R K : Type*} [CommRing R] [Field K] (ev : Fin 3 → R →+* K)
    {f g : R} (hf : ev 2 f = 1) (hg : ev 2 g = 1) (H : R) :
    ev 2 (GSTNativeCenteredPatchBirth.centered H f g 2 1 *
      GSTNativeCenteredPatchBirth.centered H f g 1 2) = 4 := by
  simp only [GSTNativeCenteredPatchBirth.centered_eq, map_mul, map_natCast, hf, hg, mul_one,
    one_mul] <;> ring

/-- If the two returns annihilate each other ("pairwise disjoint"), the characteristic divides 2. -/
theorem disjoint_returns_force_two_eq_zero {R K : Type*} [CommRing R] [Field K]
    (ev : Fin 3 → R →+* K) {f g : R} (hf : ev 2 f = 1) (hg : ev 2 g = 1) (H : R)
    (h : GSTNativeCenteredPatchBirth.centered H f g 2 1 *
      GSTNativeCenteredPatchBirth.centered H f g 1 2 = 0) : (2 : K) = 0 := by
  have h4 : (4 : K) = 0 := by
    rw [← returns_meet_at_center ev hf hg H, h, map_zero]
  have h22 : (2 : K) * (2 : K) = 0 := by rw [← h4]; norm_num
  exact (mul_eq_zero.mp h22).elim id id

/-- If the seven-return section vanishes identically, the characteristic divides 14. -/
theorem sevenReturn_zero_forces_14_eq_zero {R K : Type*} [CommRing R] [Field K]
    (ev : Fin 3 → R →+* K) {f g : R} (hf : ev 2 f = 1) (hg : ev 2 g = 1) (H : R)
    (h : GSTNativeCenteredPatchBirth.sevenReturn H f g = 0) : (14 : K) = 0 := by
  rw [← sevenReturn_center_read ev hf hg H, h, map_zero]

/-- **Degenerate case `m = 0`.** Every jet condition of the candidate is then vacuous. -/
theorem jets_vacuous_order_zero {R K : Type*} [CommRing R] [Field K] (ev : Fin 3 → R →+* K)
    (f g H a b : R) :
    GSTNativeCenteredPatchBirth.sectionAt H f g a b - (H + a) ∈ (RingHom.ker (ev 0)) ^ 0 ∧
    GSTNativeCenteredPatchBirth.sectionAt H f g a b - (H + b) ∈ (RingHom.ker (ev 1)) ^ 0 ∧
    GSTNativeCenteredPatchBirth.sectionAt H f g a b - (H + a + b + a * b) ∈
      (RingHom.ker (ev 2)) ^ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [ker_pow_zero] <;> exact Submodule.mem_top

/-- At `m = 0` the zero jets are admissible and the interaction never occurs. -/
theorem interaction_can_vanish_order_zero {R K : Type*} [CommRing R] [Field K]
    (ev : Fin 3 → R →+* K) (H a b : R) :
    MarkJets R K ev 0 0 0 ∧ GSTNativeCenteredPatchBirth.centered H 0 0 a b = 0 ∧
      GSTNativeCenteredPatchBirth.sevenReturn H 0 0 = 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> first
    | (rw [ker_pow_zero]; exact Submodule.mem_top)
    | simp [GSTNativeCenteredPatchBirth.centered_eq]
    | simp [GSTNativeCenteredPatchBirth.sevenReturn_eq]

/-- The owner's selector at order zero is identically zero (`wave 0 u = 1 - (1 - u^0)^0`). -/
theorem wave_order_zero {R : Type*} [CommRing R] (u : R) :
    GSTNativeMarkedFiniteJet.wave 0 u = 0 := by
  simp [GSTNativeMarkedFiniteJet.wave]

/-- The three-mark model: `R = K³`, the `i`-th mark is the `i`-th coordinate. -/
def threeMarkEval (K : Type*) [Field K] (i : Fin 3) : (Fin 3 → K) →+* K :=
  Pi.evalRingHom (fun _ : Fin 3 => K) i

theorem threeMark_hc (K : Type*) [Field K] : ∀ (i : Fin 3) (x : K),
    threeMarkEval K i (fun _ => x) = x := fun i x => rfl

theorem threeMark_hsep (K : Type*) [Field K] : ∀ i j : Fin 3, i ≠ j →
    ∃ v : Fin 3 → K, threeMarkEval K i v ≠ threeMarkEval K j v := by
  intro i j h
  refine ⟨Pi.single i 1, ?_⟩
  simp [threeMarkEval, Pi.single_apply, Ne.symm h]

/-- In the three-mark model the interaction `f*g` is exactly the center point. -/
theorem threeMark_interaction (K : Type*) [Field K] :
    (Pi.single (0 : Fin 3) (1 : K) + Pi.single 2 1) * (Pi.single 1 (1 : K) + Pi.single 2 1) =
      Pi.single 2 (1 : K) := by
  ext i
  fin_cases i <;> simp

#print axioms markJets_of_interaction
#print axioms interaction_reads
#print axioms interaction_ne_zero
#print axioms sevenReturn_center_read
#print axioms returns_meet_at_center
#print axioms disjoint_returns_force_two_eq_zero
#print axioms sevenReturn_zero_forces_14_eq_zero
#print axioms jets_vacuous_order_zero
#print axioms interaction_can_vanish_order_zero
#print axioms wave_order_zero
#print axioms threeMark_hsep
#print axioms threeMark_interaction

/-! ## §A3 The witness world: silence is preserved by every licensed word -/

section Witness

open GLMSingleWord

/-- Products of licensed words are licensed words: the word algebra is `ℚ[X,Y]/(X,Y)²`. -/
theorem word_mul (c a b c' a' b' : ℚ) :
    GLMSingleWord.word c a b * GLMSingleWord.word c' a' b' =
      GLMSingleWord.word (c * c') (c * a' + c' * a) (c * b' + c' * b) := by
  ext w
  rw [Module.End.mul_apply]
  simp only [GLMSingleWord.word_apply, map_add, map_smul, GLMSingleWord.X_sq,
    GLMSingleWord.Y_sq, GLMSingleWord.X_Y_sq, GLMSingleWord.Y_X_sq, smul_zero, add_zero]
  ring

/-- A `q`-silent vector stays `q`-silent under one licensed word (`q = proj₀`). -/
theorem silent_under_word {w : Wit} (hw : LinearMap.proj 0 w = 0) (c a b : ℚ) :
    LinearMap.proj 0 (GLMSingleWord.word c a b w) = 0 := by
  rw [GLMSingleWord.word_apply]
  simp [GLMSingleWord.X_apply, GLMSingleWord.Y_apply, hw]

/-- **Silence is invariant.** For any list of licensed words, their product carries every
`q`-silent vector to a `q`-silent vector. -/
theorem silent_under_products (ws : List (Module.End ℚ Wit))
    (hws : ∀ W ∈ ws, ∃ c a b : ℚ, W = GLMSingleWord.word c a b) :
    ∀ w : Wit, LinearMap.proj 0 w = 0 → LinearMap.proj 0 ((ws.prod) w) = 0 := by
  induction ws with
  | nil => intro w hw; simpa using hw
  | cons W ws ih =>
    obtain ⟨c, a, b, rfl⟩ := hws W (by simp)
    intro w hw
    rw [List.prod_cons, Module.End.mul_apply]
    exact silent_under_word (ih (fun W' hW' => hws W' (by simp [hW'])) w hw) c a b

/-- The acceptance target is TRUE at the witness world: a fresh pulse is seen by `q`. -/
theorem witness_target_true :
    ∃ Z : Wit, LinearMap.proj 0 ((LinearMap.id : Wit →ₗ[ℚ] Wit) Z) ≠ 0 :=
  ⟨![1, 0, 0], by simp⟩

/-- In the witness world the product of the two letters is zero: a "product interaction" of the
two licensed letters reads zero on every vector, visible or not. -/
theorem letters_product_zero (w : Wit) : (GLMSingleWord.X * GLMSingleWord.Y) w = 0 := by
  rw [Module.End.mul_apply]
  exact GLMSingleWord.X_Y_sq w

#print axioms word_mul
#print axioms silent_under_word
#print axioms silent_under_products
#print axioms witness_target_true
#print axioms letters_product_zero

end Witness

/-! ## §B1 Constant geometry at a fixed world (typed against the repository) -/

section Typed

open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
  GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
  GSTNativeCodimensionCyclePresentation GSTNativeActualPulseRange
  GSTClassicalHodgeStage2GSemanticRigidity GSTNativeStalkPacket

variable (V : SmoothProjectiveComplexScheme)

/-- The acceptance predicate of a record `H` at grade `p` and reading `q`: a genuine pulse on
THIS `V.X` whose class has a nonzero `q`-read. -/
def Accept (H : HodgeBigradedBettiData V) (p : ℕ)
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ) : Prop :=
  ∃ Z ∈ pulseSet V p, q (H.cycleClass p Z) ≠ 0

/-- The acceptance target with its ticket hypotheses. -/
def TicketAccept (H : HodgeBigradedBettiData V) (p : ℕ)
    (α : RationalSingularCohomology H.analytification (2 * p))
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ) : Prop :=
  α ∈ rationalHodgeSubspace (H.hodgeBigrading p) → q α ≠ 0 → Accept V H p q

/-- **THE ZERO RECORD NEVER HITS.** -/
theorem accept_zeroCycleClassData (H : HodgeBigradedBettiData V) (p : ℕ)
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ) :
    ¬ Accept V (zeroCycleClassData H) p q := by
  rintro ⟨Z, hZ, hq⟩
  apply hq
  rw [show (zeroCycleClassData H).cycleClass p Z = 0 from rfl, map_zero]

/-- The zero record keeps the ticket: same bigrading, same Hodge fibre. -/
theorem zeroCycleClassData_ticket (H : HodgeBigradedBettiData V) (p : ℕ)
    (α : RationalSingularCohomology H.analytification (2 * p)) :
    (α ∈ rationalHodgeSubspace ((zeroCycleClassData H).hodgeBigrading p) ↔
      α ∈ rationalHodgeSubspace (H.hodgeBigrading p)) := Iff.rfl

/-- Transport a grade-`p` class map to grade `p'` along `p = p'`. -/
def transportGrade (A : AnalytificationData V) {p p' : ℕ} (h : p = p')
    (T : codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology A (2 * p)) :
    codimensionCycles V.X p' →ₗ[ℚ] RationalSingularCohomology A (2 * p') :=
  @Eq.rec ℕ p (fun n _ => codimensionCycles V.X n →ₗ[ℚ] RationalSingularCohomology A (2 * n))
    T p' h

/-- A class map concentrated at grade `p`. -/
noncomputable def gradeRead (A : AnalytificationData V) (p : ℕ)
    (T : codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology A (2 * p)) (p' : ℕ) :
    codimensionCycles V.X p' →ₗ[ℚ] RationalSingularCohomology A (2 * p') :=
  if h : p = p' then transportGrade V A h T else 0

theorem gradeRead_self (A : AnalytificationData V) (p : ℕ)
    (T : codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology A (2 * p)) :
    gradeRead V A p T p = T := dif_pos rfl

/-- **THE HIT RECORD.** Same analytification, same bigrading, class map `Z ↦ λ Z • α`. -/
noncomputable def hitDatum (H : HodgeBigradedBettiData V) (p : ℕ)
    (T : codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology H.analytification (2 * p)) :
    HodgeBigradedBettiData V where
  analytification := H.analytification
  hodgeBigrading := H.hodgeBigrading
  cycleClass := gradeRead V H.analytification p T

theorem hitDatum_cycleClass (H : HodgeBigradedBettiData V) (p : ℕ)
    (T : codimensionCycles V.X p →ₗ[ℚ] RationalSingularCohomology H.analytification (2 * p)) :
    (hitDatum V H p T).cycleClass p = T :=
  gradeRead_self V H.analytification p T

/-- The hit record hits, through a genuine atom cycle on `V.X`. -/
theorem hitDatum_accept (H : HodgeBigradedBettiData V) (p : ℕ)
    (α : RationalSingularCohomology H.analytification (2 * p))
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ) (hq : q α ≠ 0)
    (x : CodimensionPoint V.X p) :
    Accept V (hitDatum V H p ((GSTNativeStalkPacket.pointRead x).smulRight α)) p q := by
  refine ⟨codimensionPointCycle V.X p x, genuine_atom_mem V p x, ?_⟩
  simpa [hitDatum_cycleClass, LinearMap.smulRight_apply] using hq

/-- The ticket is accepted at the hit record (same bigrading as `H`). -/
theorem ticketAccept_hitDatum (H : HodgeBigradedBettiData V) (p : ℕ)
    (α : RationalSingularCohomology H.analytification (2 * p))
    (hα : α ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ) (hq : q α ≠ 0)
    (x : CodimensionPoint V.X p) :
    TicketAccept V (hitDatum V H p ((GSTNativeStalkPacket.pointRead x).smulRight α)) p α q :=
  fun _ _ => hitDatum_accept V H p α q hq x

/-- The ticket is NOT accepted at the zero record, although it is a ticket there. -/
theorem ticketAccept_zeroCycleClassData (H : HodgeBigradedBettiData V) (p : ℕ)
    (α : RationalSingularCohomology H.analytification (2 * p))
    (hα : α ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ) (hq : q α ≠ 0) :
    ¬ TicketAccept V (zeroCycleClassData H) p α q := by
  intro h
  exact accept_zeroCycleClassData V H p q (h hα hq)

/-- **THE CONSTANT-GEOMETRY MODEL.** Two records on the same `V`: same analytification, same
bigrading at every grade (hence same pulse set, same ticket, same reading); opposite truth. -/
theorem constant_geometry_model (H : HodgeBigradedBettiData V) (p : ℕ)
    (α : RationalSingularCohomology H.analytification (2 * p))
    (hα : α ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ) (hq : q α ≠ 0)
    (x : CodimensionPoint V.X p) :
    (zeroCycleClassData H).analytification =
        (hitDatum V H p ((GSTNativeStalkPacket.pointRead x).smulRight α)).analytification ∧
    (∀ p' : ℕ, (zeroCycleClassData H).hodgeBigrading p' =
      (hitDatum V H p ((GSTNativeStalkPacket.pointRead x).smulRight α)).hodgeBigrading p') ∧
    ¬ TicketAccept V (zeroCycleClassData H) p α q ∧
    TicketAccept V (hitDatum V H p ((GSTNativeStalkPacket.pointRead x).smulRight α)) p α q :=
  ⟨rfl, fun _ => rfl, ticketAccept_zeroCycleClassData V H p α hα q hq,
    ticketAccept_hitDatum V H p α hα q hq x⟩

/-- The zero record satisfies every spine law (the repository's own `zeroCycleClassSpine`). -/
theorem zeroRecord_has_spine (H : HodgeBigradedBettiData V) :
    Nonempty (GSTClassicalHodgeGeometricCycleClassSpine.GeometricCycleClassSpine V
      (zeroCycleClassData H)) :=
  ⟨GSTClassicalHodgeGeometricCycleClassSpine.zeroCycleClassSpine H⟩

/-- At the stash bigrading every positive-grade ticket is zero, so no reading with `q α ≠ 0`
exists: the acceptance target is VACUOUS there. -/
theorem stash_ticket_is_zero (A : AnalytificationData V) (p : ℕ) (hp : 0 < p)
    (α : RationalSingularCohomology A (2 * p))
    (hα : α ∈ rationalHodgeSubspace
      (GSTPositiveDimensionalLiveCoreKit.stashBigrading _ (2 * p))) :
    α = 0 := by
  rw [GSTPositiveDimensionalLiveCoreKit.rationalHodgeSubspace_stash_eq_bot p hp] at hα
  exact Submodule.mem_bot.mp hα

/-- The candidate's source, verbatim: the conclusions of `exact_interaction`,
`sevenReturn_jets` and `translated_exterior_all` under their own hypotheses. -/
def CandidateSource {R K : Type*} [CommRing R] [Field K] (ev : Fin 3 → R →+* K) (c : K →+* R)
    (hc : ∀ i x, ev i (c x) = x) (hsep : ∀ i j, i ≠ j → ∃ v : R, ev i v ≠ ev j v)
    (m j t i : ℕ) (ht : t ≤ 2) : Prop :=
  (∃ f g : R, ∀ H a b : R,
      GSTNativeCenteredPatchBirth.sectionAt H f g a b - (H + a) ∈ (RingHom.ker (ev 0)) ^ m ∧
      GSTNativeCenteredPatchBirth.sectionAt H f g a b - (H + b) ∈ (RingHom.ker (ev 1)) ^ m ∧
      GSTNativeCenteredPatchBirth.sectionAt H f g a b - (H + a + b + a * b) ∈
        (RingHom.ker (ev 2)) ^ m) ∧
  (∃ f g : R, ∀ H : R,
      GSTNativeCenteredPatchBirth.sevenReturn H f g ∈ (RingHom.ker (ev 0)) ^ m ∧
      GSTNativeCenteredPatchBirth.sevenReturn H f g ∈ (RingHom.ker (ev 1)) ^ m ∧
      GSTNativeCenteredPatchBirth.sevenReturn H f g - 14 ∈ (RingHom.ker (ev 2)) ^ m) ∧
  GSTNativeWaveIIExteriorBirth.exteriorShift j t i = if t = 2 ∧ i = j + 2 then 4 else 0

/-- **The candidate's source is record-blind.** It holds at every pair of records on every
world: the proof term never mentions `V`, `H₀` or `H₁`. -/
theorem candidateSource_record_blind {R K : Type*} [CommRing R] [Field K]
    (H₀ H₁ : HodgeBigradedBettiData V)
    (ev : Fin 3 → R →+* K) (c : K →+* R) (hc : ∀ i x, ev i (c x) = x)
    (hsep : ∀ i j, i ≠ j → ∃ v : R, ev i v ≠ ev j v) (m j t i : ℕ) (ht : t ≤ 2) :
    CandidateSource ev c hc hsep m j t i ht :=
  ⟨GSTNativeCenteredPatchBirth.exact_interaction ev c hc hsep m,
    GSTNativeCenteredPatchBirth.sevenReturn_jets ev c hc hsep m,
    GSTNativeWaveIIExteriorBirth.translated_exterior_all j t i ht⟩

/-- **The candidate's source does not imply the target.** Same world, same patch data: the
source holds, the target fails at the zero record and holds at the hit record. -/
theorem candidate_source_without_target {R K : Type*} [CommRing R] [Field K]
    (H : HodgeBigradedBettiData V) (p : ℕ)
    (α : RationalSingularCohomology H.analytification (2 * p))
    (hα : α ∈ rationalHodgeSubspace (H.hodgeBigrading p))
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ) (hq : q α ≠ 0)
    (x : CodimensionPoint V.X p)
    (ev : Fin 3 → R →+* K) (c : K →+* R) (hc : ∀ i x, ev i (c x) = x)
    (hsep : ∀ i j, i ≠ j → ∃ v : R, ev i v ≠ ev j v) (m j t i : ℕ) (ht : t ≤ 2) :
    CandidateSource ev c hc hsep m j t i ht ∧
      ¬ TicketAccept V (zeroCycleClassData H) p α q ∧
      TicketAccept V (hitDatum V H p ((GSTNativeStalkPacket.pointRead x).smulRight α)) p α q :=
  ⟨candidateSource_record_blind (zeroCycleClassData H)
      (hitDatum V H p ((GSTNativeStalkPacket.pointRead x).smulRight α)) ev c hc hsep m j t i ht,
    ticketAccept_zeroCycleClassData V H p α hα q hq,
    ticketAccept_hitDatum V H p α hα q hq x⟩

/-- At the zero record the atom side of `GSTNativeActualQFSL.actual_q_hit_iff_atom_hit` is
FALSE: every atom reads `q 0`. -/
theorem atom_hit_zeroCycleClassData (H : HodgeBigradedBettiData V) (p : ℕ)
    (q : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ] ℚ) :
    ¬ ∃ x : CodimensionPoint V.X p,
      q ((zeroCycleClassData H).cycleClass p (codimensionPointCycle V.X p x)) ≠ 0 := by
  rintro ⟨x, hx⟩
  apply hx
  rw [show (zeroCycleClassData H).cycleClass p (codimensionPointCycle V.X p x) = 0 from rfl,
    map_zero]

#print axioms accept_zeroCycleClassData
#print axioms zeroCycleClassData_ticket
#print axioms gradeRead_self
#print axioms hitDatum_cycleClass
#print axioms hitDatum_accept
#print axioms ticketAccept_hitDatum
#print axioms ticketAccept_zeroCycleClassData
#print axioms constant_geometry_model
#print axioms zeroRecord_has_spine
#print axioms stash_ticket_is_zero
#print axioms candidateSource_record_blind
#print axioms candidate_source_without_target
#print axioms atom_hit_zeroCycleClassData

/-! ## §B2 The label/address mismatch (typed against the repository) -/

open GSTGeometricTargetSpace GSTGeometricTargetSpaceExtension GSTNCohomology GSTNCohomologyV3
  GSTPersistentDFold

/-- The owner's gated program is silent at an address whose letter is zero. -/
theorem gated_source_idle {I A B : Type*} [AddCommGroup A] [Module ℚ A] [AddCommGroup B]
    [Module ℚ B] {cl : A →ₗ[ℚ] B} [DecidableEq I] (z : I → A) (a : I) (h : z a = 0) (d : I) :
    (GSTPersistentDFoldGraph.GatedPulses.program (cl := cl) z).source d a = 0 := by
  by_cases hda : d = a <;> simp [GSTPersistentDFoldGraph.GatedPulses.program, h, hda]

/-- The owner's permanent-reserve program is silent at the idle address, at every fold:
`(program (V, p) H).source d none = 0`. -/
theorem owner_program_idle (p : ℕ) (H : HodgeBigradedBettiData V)
    (d : GSTPermanentGeometryReserve.Address) :
    (GSTPermanentGeometryReserve.program (V, p) H).source d none = 0 := by
  classical
  exact gated_source_idle (cl := H.cycleClass p) (GSTPermanentGeometryReserve.source (V, p))
    none (by rfl) d

/-- **THE MISMATCH TERM.** One hole with nonzero coordinate `1`; its carrier label is the genuine
codimension-`p` point `c` (so `hnav` certifies the carrier's gate through `labelCarrier`); its
address is the IDLE address `none`. Every field of the record is satisfied; the packet is the
hole packet of that very labeling (`hpacket`). -/
noncomputable def idleAddressExtension (p ell : ℕ) (H : HodgeBigradedBettiData V)
    (c : CodimensionPoint V.X p) :
    GeometricTargetExtension (GSTPermanentGeometryReserve.program (V, p) H) V p ell where
  core := enrichWithCarry V p ell 0 zero_lt_four 0
  chart := coreChart V p ell (enrichWithCarry V p ell 0 zero_lt_four 0)
  stage := 0
  shape := GSTPermanentGeometryReserve.canonicalNShape 1
  gate := fun _ => (1 : ℚ)
  holes := fun _ => (1 : ℚ)
  labelCarrier := fun _ => (Option.some c : Option (CodimensionPoint V.X p))
  labelAddress := fun _ => (Option.none : GSTPermanentGeometryReserve.Address)
  depth := 0
  exotic := fun _ => (0 : ℚ)
  residual := 0
  packet := GSTPersistentDFold.Program.holePacket (GSTPermanentGeometryReserve.canonicalNShape 1)
    (fun _ => (Option.none : GSTPermanentGeometryReserve.Address)) (fun _ => (1 : ℚ))
  wave := (GSTPersistentDFold.Program.holePacket (GSTPermanentGeometryReserve.canonicalNShape 1)
    (fun _ => (Option.none : GSTPermanentGeometryReserve.Address)) (fun _ => (1 : ℚ)), 0, 0)
  hchartZ := fun _ => rfl
  hchartY := fun _ => rfl
  hchartY' := fun _ => rfl
  hstage := Nat.le_refl _
  hnav := by
    intro i x hx
    have hxc : c = x := Option.some.inj hx
    subst hxc
    rfl
  hpacket := rfl
  hexotic := by
    intro i
    exact absurd i.2 (Nat.not_lt_zero i.val)
  hwave := rfl

/-- The nonzero hole at the idle address births NOTHING: the owner's own `packet_birth`
collapses to `1 • source d none = 0` at every fold `d`. -/
theorem idleAddressExtension_birth (p ell : ℕ) (H : HodgeBigradedBettiData V)
    (c : CodimensionPoint V.X p) (d : GSTPermanentGeometryReserve.Address) :
    (GSTPermanentGeometryReserve.program (V, p) H).birth d
      (idleAddressExtension V p ell H c).packet = 0 := by
  rw [GSTGeometricTargetSpaceExtension.packet_birth]
  apply Finset.sum_eq_zero
  intro j _
  have hidle : (GSTPermanentGeometryReserve.program (V, p) H).source d
      ((idleAddressExtension V p ell H c).labelAddress j) = 0 :=
    owner_program_idle V p H d
  rw [hidle, smul_zero]

/-- The semantic law a genuine carrier–address admission would have to prove: a nonzero hole
is addressed at the SAME genuine point its carrier label names, on THIS chart. -/
def CarrierAddressCompatible (k : GSTPermanentGeometryReserve.Chart) (s : GSTNCohomology.NShape)
    (holes : GSTNCohomologyV3.HoleCoordinates s)
    (labelCarrier : Fin s.holes → Option (CodimensionPoint k.1.X k.2))
    (labelAddress : Fin s.holes → GSTPermanentGeometryReserve.Address) : Prop :=
  ∀ i : Fin s.holes, holes i ≠ 0 →
    ∃ x : CodimensionPoint k.1.X k.2, labelCarrier i = some x ∧ labelAddress i = some ⟨k, x⟩

/-- The mismatch term violates that law although it satisfies every record field. -/
theorem idleAddressExtension_violates (p ell : ℕ) (H : HodgeBigradedBettiData V)
    (c : CodimensionPoint V.X p) :
    ¬ CarrierAddressCompatible (V, p) (idleAddressExtension V p ell H c).shape
      (idleAddressExtension V p ell H c).holes (idleAddressExtension V p ell H c).labelCarrier
      (idleAddressExtension V p ell H c).labelAddress := by
  intro h
  have hne : (idleAddressExtension V p ell H c).holes 0 ≠ 0 := by
    show (1 : ℚ) ≠ 0
    exact one_ne_zero
  obtain ⟨x, -, ha⟩ := h 0 hne
  exact Option.noConfusion ha

#print axioms gated_source_idle
#print axioms owner_program_idle
#print axioms idleAddressExtension_birth
#print axioms idleAddressExtension_violates

end Typed

end GLMJanW16
