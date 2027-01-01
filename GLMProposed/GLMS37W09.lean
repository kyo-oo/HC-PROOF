/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W09)

# Ample-carrier blindness (task B.9: the lower-grade center)

Abstract content of DOT's sentence
(`research/proof-assembly/gst-auto-runs/2027-01-01-0953-ist.md`, §2, line 36):

  "Important: smooth ample C gives all p-primes inside reg blind; genuine q
   hit needs singular-contact or nonample/nonsplit carrier geometry."

`C` is a ℚ-vector space of cycles carried by a lower-grade (ample) center,
`cl : C →ₗ[ℚ] F` is the cycle-class map into the ℚ-space `F` of classes,
`h : F` is the ample power `H^p`, and `Z : ι → C` is a family of cycles on
that carrier. The ONLY hypothesis is that each class is a multiple of `h`:
`(∀ i, ∃ a : ℚ, cl (Z i) = a • h)`.

(a) `span_le_singleton`        : the classes of the family span inside the line of `h`;
(b) `ample_carrier_blind`      : a detector `q` with `q h = 0` reads zero on every `Z i`;
    `ample_carrier_span_blind` : ... and vanishes on the whole span of the family;
(c) `ample_carrier_cannot_pay` : `α ∉ span ℚ {h}` is read by a detector `q` with
                                 `q h = 0`, so NO cycle on the ample carrier is read by it.

This is linear algebra only. It records WHY an ample carrier cannot pay; it does
NOT construct the non-ample / singular-contact carrier that could.
-/
import Mathlib

namespace GLMS37W09

variable {ι C F : Type*} [AddCommGroup C] [Module ℚ C] [AddCommGroup F] [Module ℚ F]

/-- (a) Every class on the ample carrier is a multiple of `h`, so the span of
the family's classes is contained in the line of `h`. -/
theorem span_le_singleton (cl : C →ₗ[ℚ] F) (h : F) (Z : ι → C)
    (hZ : ∀ i, ∃ a : ℚ, cl (Z i) = a • h) :
    Submodule.span ℚ (Set.range (fun i => cl (Z i))) ≤ Submodule.span ℚ {h} := by
  apply Submodule.span_le.mpr
  rintro y ⟨i, rfl⟩
  obtain ⟨a, ha⟩ := hZ i
  show cl (Z i) ∈ ↑(ℚ ∙ h)
  rw [ha]
  exact Submodule.smul_mem _ a
    (Submodule.subset_span (Set.mem_singleton_iff.mpr rfl))

/-- A detector that kills the ample power kills the whole line of `h`. -/
theorem ampleLine_le_ker (h : F) (q : F →ₗ[ℚ] ℚ) (hq : q h = 0) :
    Submodule.span ℚ {h} ≤ LinearMap.ker q := by
  apply Submodule.span_le.mpr
  exact Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr hq)

/-- (b) Blindness of the ample carrier: a detector that kills the ample power
`H^p` reads zero on EVERY cycle carried by the ample center. -/
theorem ample_carrier_blind (cl : C →ₗ[ℚ] F) (h : F) (Z : ι → C)
    (hZ : ∀ i, ∃ a : ℚ, cl (Z i) = a • h)
    (q : F →ₗ[ℚ] ℚ) (hq : q h = 0) (i : ι) : q (cl (Z i)) = 0 := by
  obtain ⟨a, ha⟩ := hZ i
  rw [ha, LinearMap.map_smul, hq, smul_zero]

/-- (b, span form) The whole span of the family lies in the kernel of `q`. -/
theorem ample_carrier_span_le_ker (cl : C →ₗ[ℚ] F) (h : F) (Z : ι → C)
    (hZ : ∀ i, ∃ a : ℚ, cl (Z i) = a • h)
    (q : F →ₗ[ℚ] ℚ) (hq : q h = 0) :
    Submodule.span ℚ (Set.range (fun i => cl (Z i))) ≤ LinearMap.ker q :=
  le_trans (span_le_singleton cl h Z hZ) (ampleLine_le_ker h q hq)

/-- (b, pointwise form) `q` vanishes on every class in the span of the family. -/
theorem ample_carrier_span_blind (cl : C →ₗ[ℚ] F) (h : F) (Z : ι → C)
    (hZ : ∀ i, ∃ a : ℚ, cl (Z i) = a • h)
    (q : F →ₗ[ℚ] ℚ) (hq : q h = 0) {y : F}
    (hy : y ∈ Submodule.span ℚ (Set.range (fun i => cl (Z i)))) : q y = 0 :=
  LinearMap.mem_ker.mp (ample_carrier_span_le_ker cl h Z hZ q hq hy)

/-- (c) The ample carrier cannot pay: a class `α` off the ample line is read
by a detector that is blind on the whole ample line (same call shape as the
owner's `GSTRelativeGramTrace.lean:102-108`). -/
theorem ample_carrier_cannot_pay (h : F) {α : F}
    (hα : α ∉ Submodule.span ℚ {h}) :
    ∃ q : F →ₗ[ℚ] ℚ, q α ≠ 0 ∧ q h = 0 := by
  obtain ⟨q, hqα, hqmap⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem hα inferInstance
  refine ⟨q, hqα, ?_⟩
  have hmem : q h ∈ (Submodule.span ℚ {h}).map q :=
    Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_singleton_iff.mpr rfl))
  rw [hqmap] at hmem
  exact (Submodule.mem_bot ℚ).mp hmem

/-- Hence, for a target off the ample line there is a detector that reads the
target and reads ZERO on every cycle of the family: no cycle carried by the
ample carrier is certified against it. -/
theorem ample_carrier_cannot_pay_family (cl : C →ₗ[ℚ] F) (h : F) (Z : ι → C)
    (hZ : ∀ i, ∃ a : ℚ, cl (Z i) = a • h) {α : F}
    (hα : α ∉ Submodule.span ℚ {h}) :
    ∃ q : F →ₗ[ℚ] ℚ, q α ≠ 0 ∧ ∀ i, q (cl (Z i)) = 0 := by
  obtain ⟨q, hqα, hqh⟩ := ample_carrier_cannot_pay h hα
  exact ⟨q, hqα, fun i => ample_carrier_blind cl h Z hZ q hqh i⟩

#print axioms span_le_singleton
#print axioms ampleLine_le_ker
#print axioms ample_carrier_blind
#print axioms ample_carrier_span_le_ker
#print axioms ample_carrier_span_blind
#print axioms ample_carrier_cannot_pay
#print axioms ample_carrier_cannot_pay_family

end GLMS37W09
