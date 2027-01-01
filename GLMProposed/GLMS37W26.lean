/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W26)

THE SIGNED ANTI-RESTRICTION LAW (task D.26, linear-algebraic content).

Interpretation.  A "signed reading" on a bank `s : Finset F` of classes is a
function `w : F → ℚ`; its values on `s` are the signed coefficients with which
the detectors read the bank.  "Restriction" sends a linear detector
`q : F →ₗ[ℚ] ℚ` to its values on the bank; an "anti-restriction" of `w` is a
detector extending `w`.  Over ℚ there is no topology: the "closure" of a bank is
its span `Submodule.span ℚ (Set.range …)`.  The law proved here:

* a signed reading is the restriction of a linear detector on `F`  iff  it is
  the restriction of a linear detector on the SPAN of the bank — an
  anti-restriction living on the span survives the passage to the whole space
  (`signed_reading_extends_iff_linear_on_span`, via `LinearMap.exists_extend`);
* on a linearly independent bank EVERY signed reading admits an anti-restriction
  (`extends_of_linearIndependent`);
* on a dependent bank a signed reading admits an anti-restriction only if it
  reads zero on every linear relation of the bank (`no_extension_of_relation`);
  on an independent bank every signed reading does (`consistent_of_linearIndependent`).

Mathlib-only, no repository imports.  Never compiled in this sandbox.
-/
import Mathlib

namespace GLMS37W26

variable {F : Type*} [AddCommGroup F] [Module ℚ F]

/-- A signed reading `w` on the bank `s` extends (admits an anti-restriction)
iff some ℚ-linear detector on `F` restricts to it on the bank. -/
def SignedReadingExtends (s : Finset F) (w : F → ℚ) : Prop :=
  ∃ q : F →ₗ[ℚ] ℚ, ∀ x ∈ s, q x = w x

/-- (a1) The restriction of a linear detector always extends: by itself. -/
theorem extends_of_functional (s : Finset F) (q : F →ₗ[ℚ] ℚ) :
    SignedReadingExtends s (fun x => q x) :=
  ⟨q, fun _ _ => rfl⟩

/-- Restriction of an extendable reading to a sub-bank stays extendable. -/
theorem extends_of_subset {s t : Finset F} (hsub : t ⊆ s) {w : F → ℚ}
    (h : SignedReadingExtends s w) : SignedReadingExtends t w := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, fun x hx => hq x (hsub hx)⟩

/-- The bank read inside its own span (the closure of the bank). -/
def bankInSpan (s : Finset F) (x : ↥s) :
    Submodule.span ℚ (Set.range fun y : ↥s => (y : F)) :=
  ⟨x, Submodule.subset_span (Set.mem_range_self x)⟩

@[simp] theorem bankInSpan_coe (s : Finset F) (x : ↥s) : (bankInSpan s x : F) = x := rfl

/-- Inside its own span the bank spans everything. -/
theorem span_bankInSpan (s : Finset F) :
    Submodule.span ℚ (Set.range (bankInSpan s)) = ⊤ := by
  classical
  rw [Submodule.eq_top_iff]
  intro x
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp x.2
  have hxe : x = ∑ i : ↥s, c i • bankInSpan s i := by
    apply Submodule.coe_injective
    simpa only [Submodule.coe_sum, Submodule.coe_smul, bankInSpan_coe] using hc.symm
  rw [hxe]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- Linear independence of the bank is linear independence inside its span. -/
theorem linearIndependent_bankInSpan {s : Finset F}
    (hli : LinearIndependent ℚ (fun x : ↥s => (x : F))) :
    LinearIndependent ℚ (bankInSpan s) := by
  classical
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg i
  refine' hli g _ i
  have h := congrArg
    (fun z : Submodule.span ℚ (Set.range fun y : ↥s => (y : F)) => (z : F)) hg
  simpa only [Submodule.coe_zero, Submodule.coe_sum, Submodule.coe_smul, bankInSpan_coe] using h

/-- (a2) ANTI-RESTRICTION ON AN INDEPENDENT BANK.  Every signed reading on a
linearly independent bank extends to a ℚ-linear detector on all of `F`. -/
theorem extends_of_linearIndependent (s : Finset F) (w : F → ℚ)
    (hli : LinearIndependent ℚ (fun x : ↥s => (x : F))) :
    SignedReadingExtends s w := by
  classical
  have hli' := linearIndependent_bankInSpan hli
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range (bankInSpan s)) :=
    le_of_eq (span_bankInSpan s).symm
  obtain ⟨g, hg⟩ := LinearMap.exists_extend
    (Module.Basis.constr (Module.Basis.mk hli' hsp) ℚ (fun x => w (x : F)))
  refine' ⟨g, fun x hx => _⟩
  have h := LinearMap.congr_fun hg (Module.Basis.mk hli' hsp ⟨x, hx⟩)
  rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.constr_basis,
    Module.Basis.mk_apply hli' hsp ⟨x, hx⟩, bankInSpan_coe] at h
  exact h

/-- (a3) NO ANTI-RESTRICTION ACROSS A VIOLATED RELATION.  If the bank carries a
linear relation `∑ x ∈ s, a x • x = 0` on which the reading reads a nonzero
value `∑ x ∈ s, a x * w x ≠ 0`, then no linear detector restricts to `w`. -/
theorem no_extension_of_relation (s : Finset F) (w : F → ℚ) (a : F → ℚ)
    (hrel : ∑ x ∈ s, a x • x = 0) (hbad : ∑ x ∈ s, a x * w x ≠ 0) :
    ¬ SignedReadingExtends s w := by
  intro h
  obtain ⟨q, hq⟩ := h
  apply hbad
  have hfun : q (∑ x ∈ s, a x • x) = ∑ x ∈ s, a x * w x := by
    rw [map_sum]
    refine' Finset.sum_congr rfl fun x hx => _
    rw [map_smul, smul_eq_mul, hq x hx]
  rw [hrel, map_zero] at hfun
  exact hfun.symm

/-- THE SURVIVAL LAW.  A signed reading on the bank extends to a linear detector
on `F` iff it is already the restriction of a linear detector on the SPAN of the
bank: an anti-restriction living on the span (the closure) survives the passage
to the whole space. -/
theorem signed_reading_extends_iff_linear_on_span (s : Finset F) (w : F → ℚ) :
    SignedReadingExtends s w ↔
      ∃ f : Submodule.span ℚ (Set.range fun y : ↥s => (y : F)) →ₗ[ℚ] ℚ,
        ∀ x : ↥s, f (bankInSpan s x) = w (x : F) := by
  constructor
  · rintro ⟨q, hq⟩
    refine' ⟨q.comp (Submodule.subtype _), fun x => _⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, bankInSpan_coe]
    exact hq x x.2
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := LinearMap.exists_extend f
    refine' ⟨g, fun x hx => _⟩
    have h := LinearMap.congr_fun hg (bankInSpan s ⟨x, hx⟩)
    rw [LinearMap.comp_apply, Submodule.subtype_apply, bankInSpan_coe] at h
    exact h.trans (hf ⟨x, hx⟩)

/-- On a linearly independent bank every signed reading is consistent: it reads
zero on every linear relation of the bank. -/
theorem consistent_of_linearIndependent (s : Finset F) (w : F → ℚ)
    (hli : LinearIndependent ℚ (fun x : ↥s => (x : F))) (a : F → ℚ)
    (hrel : ∑ x ∈ s, a x • x = 0) : ∑ x ∈ s, a x * w x = 0 := by
  by_contra h
  exact no_extension_of_relation s w a hrel h (extends_of_linearIndependent s w hli)

#print axioms extends_of_functional
#print axioms extends_of_subset
#print axioms bankInSpan_coe
#print axioms span_bankInSpan
#print axioms linearIndependent_bankInSpan
#print axioms extends_of_linearIndependent
#print axioms no_extension_of_relation
#print axioms signed_reading_extends_iff_linear_on_span
#print axioms consistent_of_linearIndependent

end GLMS37W26
