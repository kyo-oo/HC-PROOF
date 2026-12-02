import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GSTQuadricRing
import GSTProjectiveOverC

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# THE QUADRIC WORLD CARRIER (STRIKE 126, F2a — the algebraic core)

THE CARRIER MODULE of the genuine quadric world construction, on the
CI-green substrate `GSTQuadricRing.lean` (strike 125, run 46795253509
at 6b32fc57): the smooth split quadric hypersurface of dimension `2m`
in `P^{2m+1}`, presented as the `Proj` of the split-quadric quotient
grading — the strike-123/124 design, the front the realization weld's
plug-in interface demands.

THIS MODULE lands the carrier's algebraic core (the exact mirror of the
CI-green `GSTFiniteLineWorldCarrier` presentation, transposed from the
cross-monomial quotient to the split-quadric quotient — and CLEANER: the
arity bridge `Fin (2m+1+1) ≃ Fin (2m+2)` is pure addition, so unlike the
finite-line bridge (whose `2M-1+1` carries a truncated subtraction and a
`NeZero M`), NO positivity bookkeeping is needed anywhere):

* `quadricScheme m` — `Proj (quadGrading m)` (the scheme carrier);
* `quadricStructureMap m` — the structure morphism to `Spec(C)`, in the
  corpus's `projectiveSpaceToBase` shape (`Proj.toSpecZero` composed with
  the `Spec.map` of the degree-zero scalar algebra map);
* `quadFinEquiv` / `ambientQuotientHom` / `quadGradedQuotientHom` — the
  arity bridge `Fin (2m+1+1) ≃ Fin (2m+2)` and the graded quotient
  presentation, whose `Proj.map` is the closed embedding of the quadric
  world into `P^{2m+1}`;
* `quad_irrelevant_le` — the irrelevant-ideal hypothesis for the
  embedding's `Proj.map` (the piecewise lift through the image grading,
  the rename back-lift, the arity roundtrip);
* `quadricEmbedding m` — `Proj.map` of the graded quotient presentation
  (the `ProjectiveOverC` witness's immersion — the closed-immersion
  certification is the chartwise battle of `GSTQuadricClosedImmersion`,
  the second slab of STRIKE 126).

When the carrier lands, the remaining front is the F2b smoothness (the
chart-equivalence kill) and the F3 analytification with the ruling-swap
realized word — then `quadric_world_pattern_closure` closes BOTH
conjecture forms at the quadric world at EVERY even dimension `2m`, the
first genuine positive-dimensional world.

Honesty ledger: every statement is proved unconditionally. No `sorry`, no
new axioms, no `native_decide`. The GitHub CI lane
`gst-quadric-closed-immersion.yml` owns the kernel check.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry CategoryTheory
open GSTProjectiveOverC GSTQuadricRing
open MvPolynomial DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GSTQuadricWorldCarrier

/-! ## §1 The scheme carrier and its structure map -/

/-- **THE QUADRIC SCHEME** — the `Proj` of the split-quadric quotient
grading (`quadGrading`, the CI-green strike-125 substrate).  An `abbrev`
(reducible alias), per the point-world carrier law: `rw` pattern matching
and instance synthesis run at `.instances` transparency, where a plain
`def` is opaque. -/
abbrev quadricScheme (m : ℕ) : Scheme :=
  Proj (quadGrading m)

/-- **THE STRUCTURE MORPHISM TO `Spec(C)`** — the transposed
`projectiveSpaceToBase` (GSTProjectiveOverC.lean:55-59): `Proj.toSpecZero`
to the degree-zero homogeneous piece, composed with the `Spec.map` of the
scalar algebra map.  The instances (`CommRing ↥(quadGrading m 0)` via
`SetLike.GradeZero.instCommRing`, `Algebra C ↥(quadGrading m 0)` via
`SetLike.GradeZero.instAlgebra` — both fire because `quadGrading m` is
literally a `Submodule`-family with `quadGrading_gradedMonoid`) require no
hand-rolled provisioning; `GradedRing (quadGrading m)` rides the
`GradedAlgebra` abbrev of the substrate instance. -/
noncomputable def quadricStructureMap (m : ℕ) :
    quadricScheme m ⟶ complexBase :=
  Proj.toSpecZero (quadGrading m) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (quadGrading m 0)))

/-! ## §2 The graded quotient presentation (the arity bridge) -/

/-- **THE ARITY BRIDGE** — `Fin (2m+1+1) ≃ Fin (2m+2)` (equal
cardinalities; pure addition — `2m+1+1 = 2m+2` is `omega`-visible for
every `m`, so unlike the finite-line bridge (whose `2M-1+1` carries a
truncated subtraction and a `NeZero M`), NO positivity bookkeeping is
needed: the bridge is total). -/
def quadFinEquiv (m : ℕ) : Fin (2 * m + 1 + 1) ≃ Fin (2 * m + 2) where
  toFun a := ⟨a.val, Nat.lt_of_lt_of_le a.isLt (by omega)⟩
  invFun b := ⟨b.val, Nat.lt_of_lt_of_le b.isLt (by omega)⟩
  left_inv a := by
    apply Fin.ext
    rfl
  right_inv b := by
    apply Fin.ext
    rfl

/-- **THE AMBIENT QUOTIENT HOM** — the green `quadQuotientMap`
transported along the rename of the arity bridge. -/
noncomputable def ambientQuotientHom (m : ℕ) :
    ProjectiveCoordinateRing (2 * m + 1) →ₐ[ℂ] quadQuotient m :=
  (quadQuotientMap m).comp (MvPolynomial.renameEquiv ℂ (quadFinEquiv m)).toAlgHom

theorem ambientQuotientHom_mem (m : ℕ)
    (t : ProjectiveCoordinateRing (2 * m + 1)) {n : ℕ}
    (ht : t ∈ ProjectiveGrading (2 * m + 1) n) :
    ambientQuotientHom m t ∈ quadGrading m n := by
  show quadQuotientMap m (MvPolynomial.rename ⇑(quadFinEquiv m) t) ∈ quadGrading m n
  exact quadQuotientMap_mem_quadGrading m n _
    ((mem_homogeneousSubmodule _ _).mpr
      (IsHomogeneous.rename_isHomogeneous
        ((mem_homogeneousSubmodule _ _).mp ht)))

/-- **THE GRADED QUOTIENT PRESENTATION** — the `→+*ᵍ` hom feeding
`Proj.map` (the flat `GradedRingHom` structure: the ring hom plus the
piece-preservation field). -/
noncomputable def quadGradedQuotientHom (m : ℕ) :
    ProjectiveGrading (2 * m + 1) →+*ᵍ quadGrading m where
  toRingHom := (ambientQuotientHom m).toRingHom
  map_mem := fun {_ x} hx => ambientQuotientHom_mem m x hx

private theorem ambientQuotient_surjective (m : ℕ) :
    Function.Surjective (quadGradedQuotientHom m).toRingHom := by
  intro z
  obtain ⟨t, rfl⟩ := quadQuotientMap_surjective m z
  refine ⟨MvPolynomial.renameEquiv ℂ (quadFinEquiv m).symm t, ?_⟩
  show quadQuotientMap m (MvPolynomial.rename ⇑(quadFinEquiv m)
    (MvPolynomial.rename ⇑((quadFinEquiv m).symm) t)) = quadQuotientMap m t
  rw [rename_rename, Equiv.self_comp_symm, rename_id_apply]

/-- **THE IRRELEVANT-IDEAL HYPOTHESIS** for the embedding's `Proj.map`:
the quotient's irrelevant ideal lies in the image of the ambient one.
Route: piecewise — `y ∈ quadGrading m i` (i > 0) lifts along the
image-grading to `y = quadQuotientMap t` with `t` homogeneous of degree
`i`; the rename back-lift is the ambient witness (homogeneous of the same
degree, hence in the ambient irrelevant ideal), and the arity roundtrip
closes the image equation. -/
theorem quad_irrelevant_le (m : ℕ) :
    HomogeneousIdeal.irrelevant (quadGrading m) ≤
      HomogeneousIdeal.map (quadGradedQuotientHom m)
        (HomogeneousIdeal.irrelevant (ProjectiveGrading (2 * m + 1))) := by
  show (HomogeneousIdeal.irrelevant (quadGrading m)).toIdeal ≤
    (HomogeneousIdeal.map (quadGradedQuotientHom m)
      (HomogeneousIdeal.irrelevant (ProjectiveGrading (2 * m + 1)))).toIdeal
  rw [HomogeneousIdeal.toIdeal_map, HomogeneousIdeal.toIdeal_irrelevant_le]
  intro i hi
  rw [SetLike.le_def]
  intro y hy
  obtain ⟨t, ht, hty⟩ := (mem_quadGrading m i y).mp hy
  have hsurj : Function.Surjective (quadGradedQuotientHom m).toRingHom :=
    ambientQuotient_surjective m
  show y ∈ Ideal.map (quadGradedQuotientHom m).toRingHom
    (HomogeneousIdeal.irrelevant (ProjectiveGrading (2 * m + 1))).toIdeal
  refine (Ideal.mem_map_iff_of_surjective _ hsurj).mpr
    ⟨MvPolynomial.renameEquiv ℂ (quadFinEquiv m).symm t, ?_, ?_⟩
  · show MvPolynomial.renameEquiv ℂ (quadFinEquiv m).symm t ∈
      HomogeneousIdeal.irrelevant (ProjectiveGrading (2 * m + 1))
    rw [MvPolynomial.renameEquiv_apply]
    exact HomogeneousIdeal.mem_irrelevant_of_mem (ProjectiveGrading (2 * m + 1)) hi
      ((mem_homogeneousSubmodule _ _).mpr
        (IsHomogeneous.rename_isHomogeneous
          ((mem_homogeneousSubmodule _ _).mp ht)))
  · show (quadGradedQuotientHom m)
      (MvPolynomial.renameEquiv ℂ (quadFinEquiv m).symm t) = y
    show quadQuotientMap m (MvPolynomial.rename ⇑(quadFinEquiv m)
      (MvPolynomial.rename ⇑((quadFinEquiv m).symm) t)) = y
    rw [rename_rename, Equiv.self_comp_symm, rename_id_apply]
    exact hty

/-- **THE CLOSED EMBEDDING** of the quadric world into `P^{2m+1}` —
`Proj.map` of the graded quotient presentation.  Its closed-immersion
certification (the chartwise `IsZariskiLocalAtTarget.of_iSup_eq_top`
battle, the exact mirror of the green finite-line battle) is the second
slab of STRIKE 126 (`GSTQuadricClosedImmersion`); the immersion term
itself is the `ProjectiveOverC` witness input. -/
noncomputable def quadricEmbedding (m : ℕ) :
    quadricScheme m ⟶ projectiveSpace (2 * m + 1) :=
  Proj.map (quadGradedQuotientHom m) (quad_irrelevant_le m)

/-! ## Receipts -/

#check quadricScheme
#check quadricStructureMap
#check quadFinEquiv
#check ambientQuotientHom
#check quadGradedQuotientHom
#check quad_irrelevant_le
#check quadricEmbedding

#print axioms quadricStructureMap
#print axioms quad_irrelevant_le
#print axioms quadricEmbedding

end GSTQuadricWorldCarrier

/-! ## DRAFT STATUS

Ported from the CI-green `GSTFiniteLineWorldCarrier` presentation (the
scheme, the structure map, the arity bridge, the ambient quotient hom,
the graded quotient presentation, the irrelevant-le, the embedding) with
the two transpositions: the cross-monomial quotient → the split-quadric
quotient (strike 125's green substrate), and `2M-1` → `2m+1` ambient (the
quadric lives ONE ambient dimension up: the full ring has arity `2m+2`,
the ambient projective space is `P^{2m+1}`).  The `NeZero M` bookkeeping
of the line bridge is GONE (pure-addition arity).  Kernel-checked by the
CI lane `gst-quadric-closed-immersion.yml` on push (repo law: no local
Lean, CI owns compilation).  The module is the F2a slab of the genuine
quadric world carrier; the chartwise closed-immersion certification is
`GSTQuadricClosedImmersion` (F2b, this same strike). -/
