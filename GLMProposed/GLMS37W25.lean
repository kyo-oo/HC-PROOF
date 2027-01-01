/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W25)

Task D.25 "Construct a moving conductor on X" — the MOVING LAW.

Abstract content.  `C` is a ℚ-vector space of cycles, `F` a ℚ-vector space of
classes, `cl : C →ₗ[ℚ] F` the class map (a cycle class map, or passage to a
rational equivalence class), and `q : F →ₗ[ℚ] ℚ` a detector.  A *moving family*
is `Z : T → C`, indexed by a parameter type `T`; "the move stays inside one
class" is the hypothesis `∀ t, cl (Z t) = c`.  Chow's moving lemma is the
geometric statement that such families with supports in general position
exist; it is NOT proved or even stated here.

The law proved here (pure linear algebra):

(a) `moving_preserves_reading`        — moving never changes the reading;
(b) `moving_cannot_create_visibility` — a blind class stays blind;
(c) `moving_span_eq`                  — the moved classes span the line ℚ·c
                                       (`Nonempty T` is needed; see
                                       `moving_span_of_empty`);
(d) `transverse_hit_needs_new_class`  — a transverse, read moved cycle only
                                       certifies that the ORIGINAL class was
                                       already read; transversality (a
                                       property of the support) is invisible
                                       to the detector.

Only linearity of `cl` is used.  Mathlib v4.33.0-rc2 has no Chow groups, no
rational equivalence of algebraic cycles and no moving lemma.
-/
import Mathlib

namespace GLMS37W25

variable {T C F : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup F] [Module ℚ F]
variable (cl : C →ₗ[ℚ] F) (q : F →ₗ[ℚ] ℚ)

/-! ### Reading is a function of the class, not of the support -/

/-- Two cycles with the same class are read identically by every detector:
the detector `q ∘ cl` factors through the class map. -/
theorem same_class_same_reading {z₀ z₁ : C} (h : cl z₀ = cl z₁) :
    q (cl z₀) = q (cl z₁) := by
  rw [h]

/-! ### (a) Moving preserves the reading -/

/-- A moving family is `Z : T → C` whose members all have the class `c`
(hypothesis `h`).  Moving a cycle inside its class never changes what the
detector reads. -/
theorem moving_preserves_reading (Z : T → C) {c : F} (h : ∀ t, cl (Z t) = c) (t : T) :
    q (cl (Z t)) = q c := by
  rw [h t]

/-- Along a moving family "being read" is constant and equals "the original
class is read". -/
theorem moving_read_iff (Z : T → C) {c : F} (h : ∀ t, cl (Z t) = c) (t : T) :
    q (cl (Z t)) ≠ 0 ↔ q c ≠ 0 := by
  rw [moving_preserves_reading cl q Z h t]

/-! ### (b) Moving cannot create visibility -/

/-- A blind class (read as zero) stays blind under every move inside it. -/
theorem moving_cannot_create_visibility (Z : T → C) {c : F} (hq : q c = 0)
    (h : ∀ t, cl (Z t) = c) (t : T) : q (cl (Z t)) = 0 := by
  rw [moving_preserves_reading cl q Z h t]
  exact hq

/-- Kernel form of (b): a class in the kernel of the detector has its whole
moving family inside the kernel. -/
theorem moving_stays_in_kernel (Z : T → C) {c : F} (h : ∀ t, cl (Z t) = c)
    (hker : c ∈ LinearMap.ker q) (t : T) : cl (Z t) ∈ LinearMap.ker q := by
  rw [LinearMap.mem_ker, h t]
  exact LinearMap.mem_ker.mp hker

/-! ### (c) The moved classes span the line of the original class -/

/-- The span of the classes of a moving family is exactly the line of the
original class.  `Nonempty T` is required: for an empty parameter type the
family has no member and the span is `⊥` (`moving_span_of_empty`). -/
theorem moving_span_eq [Nonempty T] (Z : T → C) {c : F} (h : ∀ t, cl (Z t) = c) :
    Submodule.span ℚ (Set.range (fun t => cl (Z t))) = Submodule.span ℚ {c} := by
  have hr : Set.range (fun t => cl (Z t)) = {c} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl⟩
      exact h t
    · rintro rfl
      exact ⟨Classical.arbitrary T, h _⟩
  rw [hr]

/-- For an empty parameter type a moving family has no member at all, so its
span is trivial.  This is the only obstruction to stating `moving_span_eq`
without `Nonempty T`. -/
theorem moving_span_of_empty [IsEmpty T] (Z : T → C) :
    Submodule.span ℚ (Set.range (fun t => cl (Z t))) = ⊥ := by
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro y
    exact isEmptyElim y
  · exact bot_le

/-- A moving conductor pays the acceptance target for the pair `(c, q)` —
i.e. some moved cycle is read — exactly when the ORIGINAL class is read. -/
theorem moving_pays_iff_original_paid [Nonempty T] (Z : T → C) {c : F}
    (h : ∀ t, cl (Z t) = c) : (∃ t, q (cl (Z t)) ≠ 0) ↔ q c ≠ 0 := by
  constructor
  · rintro ⟨t, ht⟩
    exact (moving_read_iff cl q Z h t).mp ht
  · intro hq
    exact ⟨Classical.arbitrary T, (moving_read_iff cl q Z h (Classical.arbitrary T)).mpr hq⟩

/-! ### (d) A transverse hit certifies the original class -/

/-- `Transverse` is an arbitrary predicate on cycles, e.g. "the support meets
a fixed closed subspace properly".  It is a property of the SUPPORT, hence of
the moved cycle, and it does not enter the reading.  If a moved cycle is
transverse AND read, then the original class was already read: transversality
cannot manufacture visibility out of a blind class. -/
theorem transverse_hit_needs_new_class (Transverse : C → Prop) (Z : T → C) {c : F}
    (h : ∀ t, cl (Z t) = c) (t : T) (_htrans : Transverse (Z t))
    (hit : q (cl (Z t)) ≠ 0) : q c ≠ 0 := by
  rw [← h t]
  exact hit

/-- Contrapositive, stated for a transverse family: if the class is blind, no
member of the family is read, transverse or not. -/
theorem transverse_family_stays_blind (Transverse : C → Prop) (Z : T → C) {c : F}
    (hq : q c = 0) (h : ∀ t, cl (Z t) = c) (t : T) (_htrans : Transverse (Z t)) :
    q (cl (Z t)) = 0 :=
  moving_cannot_create_visibility cl q Z hq h t

#print axioms same_class_same_reading
#print axioms moving_preserves_reading
#print axioms moving_read_iff
#print axioms moving_cannot_create_visibility
#print axioms moving_stays_in_kernel
#print axioms moving_span_eq
#print axioms moving_span_of_empty
#print axioms moving_pays_iff_original_paid
#print axioms transverse_hit_needs_new_class
#print axioms transverse_family_stays_blind

end GLMS37W25
