import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GSTQuadricWorld
import GSTClassicalHodgeAnalytificationFunctoriality

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# GATE W — THE RULING-SWAP INVOLUTION OF THE SPLIT QUADRIC (FARM-W)

THE RULING-SWAP REALIZED WORD'S GEOMETRIC CARRIER.  GATE W needs, as a
word, the involution that exchanges the two rulings of the smooth split
quadric.  This module lands its honest carrier on the CI-green quadric
world (`GSTQuadricWorld.quadricWorld m`, strike 127): the coordinate
involution `σ : X j ↦ X (2m+1-j)` of the split quadric (at `m = 1`: the
swap of the two `ℙ¹` factors of the Segre quadric `ℙ¹ × ℙ¹`).

THE MATHEMATICS.  The split quadric is `Proj` of `ℂ[x₀, …, x_{2m+1}]`
cut by the hyperbolic form `Σ_{i ≤ m} x_i · x_{2m+1-i}` (`GSTQuadricRing`).
The form is `σ`-invariant PAIRWISE (the image of `X i * X (2m+1-i)` is
`X (2m+1-i) * X i`), so `σ` descends to the quotient as a degree-preserving
ℂ-algebra automorphism, induces through `Proj.map` a scheme endomorphism
over `Spec ℂ`, and the index-level law `σ² = id` propagates to the scheme.

THE MODULE (each proof transposes a CI-green corpus pattern, cited in
place; the atlas is the finite-line rotation `GSTFiniteLineWorldCarrier`
+ the GENERAL over-base machinery of `GSTFiniteLineOverBase`, at the
quadric grading as in `GSTQuadricWorld`):

* `quadSwapEquiv m` — the index swap, an involution (`quadSwapEquiv_sq`,
  `quadSwapEquiv_symm`);
* `quadRingSwapHom m` — the coordinate-ring automorphism: its `X`-rule and
  THE FORM INVARIANCE `quadRingSwapHom m (quadricForm m) = quadricForm m`;
* `quadQuotientSwapHom m` — the descent to the quotient (`≃+*`), with the
  quotient-map square receipt (`quadQuotientSwapHom_mk`);
* `quadGradingSwapHomogeneous m n` — the gradedness receipt;
* `quadSwapGraded m` — the descended graded automorphism (`→+*ᵍ`) feeding
  `Proj.map`: its square law and irrelevant-ideal hypothesis;
* `quadricRulingInvolution m` — **THE TARGET**:
  `ComplexSchemeEndomorphism (quadricWorld m)`;
* `quadricRulingInvolution_sq` — the involution law (hom-level form), and
  `quadricRulingInvolution_isIso`.

Honesty ledger: every statement is proved unconditionally.  No `sorry`,
no new axioms, no `native_decide`.  Repo law: no local Lean — the GitHub
CI lane owns the kernel check.
-/

set_option maxHeartbeats 200000000
set_option maxRecDepth 1000000

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory
open GSTProjectiveOverC GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld
open GSTClassicalHodgeAnalytificationFunctoriality
open MvPolynomial DirectSum

-- The ambient-grading GradedRing instance is provisioned LOCALLY in
-- GSTProjectiveOverC (its `attribute [local instance]` does not export);
-- every carrier file re-provisions it — the same discipline.
attribute [local instance] MvPolynomial.gradedAlgebra

namespace GSTQuadricRulingInvolution

/-! ## §1 The coordinate swap on the index set -/

/-- **THE COORDINATE SWAP FUNCTION** `a ↦ 2m+1-a` on `Fin (2m+2)` (the
`blockRotFn` pattern, GSTFiniteLineWorldCarrier.lean:86-88). -/
def quadSwapFn (m : ℕ) : Fin (2 * m + 2) → Fin (2 * m + 2) := fun a =>
  ⟨2 * m + 1 - a.val, by omega⟩

/-- The value bridge (the swap applied). -/
theorem quadSwapFn_val (m : ℕ) (a : Fin (2 * m + 2)) :
    (quadSwapFn m a).val = 2 * m + 1 - a.val := rfl

/-- **THE INVOLUTION LAW AT THE INDEX LEVEL** (the `blockRotInvFn_fn`
pattern, GSTFiniteLineWorldCarrier.lean:95-103; the inverse IS the swap). -/
theorem quadSwapFn_sq (m : ℕ) (a : Fin (2 * m + 2)) :
    quadSwapFn m (quadSwapFn m a) = a := by
  apply Fin.ext
  show 2 * m + 1 - (2 * m + 1 - a.val) = a.val
  omega

/-- **THE COORDINATE SWAP** `σ : j ↦ 2m+1-j` (the `blockRot` pattern,
GSTFiniteLineWorldCarrier.lean:116-120). -/
def quadSwapEquiv (m : ℕ) : Fin (2 * m + 2) ≃ Fin (2 * m + 2) where
  toFun := quadSwapFn m
  invFun := quadSwapFn m
  left_inv := quadSwapFn_sq m
  right_inv := quadSwapFn_sq m

/-- The value bridge: `(σ a).val = 2m+1-a`. -/
theorem quadSwapEquiv_val (m : ℕ) (a : Fin (2 * m + 2)) :
    (quadSwapEquiv m a).val = 2 * m + 1 - a.val :=
  quadSwapFn_val m a

/-- **THE INVOLUTION LAW** `σ ∘ σ = id` (cf. `blockRotFn_pow`,
GSTFiniteLineWorldCarrier.lean:142-147). -/
theorem quadSwapEquiv_sq (m : ℕ) (a : Fin (2 * m + 2)) :
    quadSwapEquiv m (quadSwapEquiv m a) = a :=
  quadSwapFn_sq m a

/-- The symm of the swap is the swap itself (pointwise). -/
theorem quadSwapEquiv_symm_apply (m : ℕ) (a : Fin (2 * m + 2)) :
    (quadSwapEquiv m).symm a = quadSwapEquiv m a := by
  calc (quadSwapEquiv m).symm a
      = (quadSwapEquiv m).symm (quadSwapEquiv m (quadSwapEquiv m a)) := by
        rw [quadSwapEquiv_sq]
    _ = quadSwapEquiv m a := (quadSwapEquiv m).symm_apply_apply _

/-- **THE SWAP IS ITS OWN INVERSE** `σ⁻¹ = σ` (the `Equiv.ext` route, the
corpus pattern GSTWorldRecoordinationGroupoid.lean:334-336). -/
theorem quadSwapEquiv_symm (m : ℕ) : (quadSwapEquiv m).symm = quadSwapEquiv m := by
  apply Equiv.ext
  intro a
  exact quadSwapEquiv_symm_apply m a

/-- The swap sends the low member `i` of the `i`-th pair to `2m+1-i`. -/
theorem quadSwapEquiv_castLE (m : ℕ) (i : Fin (m + 1)) (h : (m : ℕ) + 1 ≤ 2 * m + 2) :
    quadSwapEquiv m (i.castLE h) =
      (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega) : Fin (2 * m + 2)) := by
  apply Fin.ext
  show 2 * m + 1 - (i.castLE h).val = 2 * m + 1 - (i : ℕ)
  rfl

/-- The swap sends the high member `2m+1-i` back to the low member `i`. -/
theorem quadSwapEquiv_mk (m : ℕ) (i : Fin (m + 1)) (h : 2 * m + 1 - (i : ℕ) < 2 * m + 2) :
    quadSwapEquiv m (Fin.mk (2 * m + 1 - (i : ℕ)) h) = i.castLE (by omega) := by
  apply Fin.ext
  show 2 * m + 1 - (2 * m + 1 - (i : ℕ)) = (i : ℕ)
  omega

/-! ## §2 The swap on the coordinate ring and the form invariance -/

/-- **THE COORDINATE-RING SWAP** — `renameEquiv` of the index swap (the
`lineRename` pattern, GSTFiniteLineWorldCarrier.lean:205-206).  An
`AlgEquiv ℂ`: a ring automorphism fixing the constants (ring face:
`(quadRingSwapHom m).toRingEquiv : quadRing m ≃+* quadRing m`). -/
def quadRingSwapHom (m : ℕ) : quadRing m ≃ₐ[ℂ] quadRing m :=
  MvPolynomial.renameEquiv ℂ (quadSwapEquiv m)

/-- The application bridge (`lineRename_apply`,
GSTFiniteLineWorldCarrier.lean:209-211). -/
theorem quadRingSwapHom_apply (m : ℕ) (p : quadRing m) :
    quadRingSwapHom m p = MvPolynomial.rename ⇑(quadSwapEquiv m) p :=
  MvPolynomial.renameEquiv_apply ℂ (quadSwapEquiv m) p

/-- **THE `X`-RULE** `σ (X j) = X (σ j)` (`lineRename_X`,
GSTFiniteLineWorldCarrier.lean:213-216). -/
theorem quadRingSwapHom_X (m : ℕ) (j : Fin (2 * m + 2)) :
    quadRingSwapHom m (X j : quadRing m) = X (quadSwapEquiv m j) := by
  rw [quadRingSwapHom_apply, rename_X]

/-- **THE `X`-RULE, EXPLICIT FORM** `σ (X j) = X (2m+1-j)` — the literal
coordinate involution of GATE W. -/
theorem quadRingSwapHom_X_val (m : ℕ) (j : Fin (2 * m + 2)) :
    quadRingSwapHom m (X j : quadRing m) =
      X (Fin.mk (2 * m + 1 - j.val) (by omega)) := by
  rw [quadRingSwapHom_X]
  apply congrArg
  apply Fin.ext
  rfl

/-- **THE INVOLUTION LAW AT THE RING LEVEL** (`rename_rename` +
`rename_id_apply`; the roundtrip pattern of
GSTFiniteLineWorldCarrier.lean:137). -/
theorem quadRingSwapHom_sq (m : ℕ) (t : quadRing m) :
    quadRingSwapHom m (quadRingSwapHom m t) = t := by
  have hcomp : (⇑(quadSwapEquiv m)) ∘ ⇑(quadSwapEquiv m) = id :=
    funext (quadSwapEquiv_sq m)
  rw [quadRingSwapHom_apply, quadRingSwapHom_apply, rename_rename, hcomp,
    rename_id_apply]

/-- **THE FORM INVARIANCE** — the hyperbolic form is `σ`-invariant,
PAIRWISE: the image of the `i`-th term is `X (2m+1-i) * X i`
(`quadSwapEquiv_castLE` / `quadSwapEquiv_mk`), the term itself by
commutativity; the sum follows by `Finset.sum_congr` (the sum transport of
`quadricForm_homogeneous`, GSTQuadricRing.lean:112-113). -/
theorem quadRingSwapHom_quadricForm (m : ℕ) :
    quadRingSwapHom m (quadricForm m) = quadricForm m := by
  unfold quadricForm
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, quadRingSwapHom_X, quadRingSwapHom_X, quadSwapEquiv_castLE,
    quadSwapEquiv_mk]
  exact mul_comm _ _

/-- **DEGREE PRESERVATION** (`lineRename_mem_homogeneousSubmodule`,
GSTFiniteLineWorldCarrier.lean:220-226). -/
theorem quadRingSwapHom_mem_homogeneousSubmodule (m : ℕ) (n : ℕ) (t : quadRing m)
    (ht : t ∈ MvPolynomial.homogeneousSubmodule (Fin (2 * m + 2)) ℂ n) :
    quadRingSwapHom m t ∈ MvPolynomial.homogeneousSubmodule (Fin (2 * m + 2)) ℂ n := by
  rw [quadRingSwapHom_apply]
  exact (mem_homogeneousSubmodule _ _).mpr
    (IsHomogeneous.rename_isHomogeneous
      ((mem_homogeneousSubmodule _ _).mp ht))

/-- The swap preserves the form set `{quadricForm m}` (the singleton
handling of `quadFormSet_homogeneous`, GSTQuadricRing.lean:126-132). -/
theorem quadRingSwapHom_mem_quadFormSet (m : ℕ) {p : quadRing m}
    (hp : p ∈ quadFormSet m) : quadRingSwapHom m p ∈ quadFormSet m := by
  unfold quadFormSet at hp ⊢
  rw [Set.mem_singleton_iff] at hp ⊢
  rw [hp]
  exact quadRingSwapHom_quadricForm m

/-- The ideal-level invariance (`lineRename_crossIdeal_map_le`,
GSTFiniteLineWorldCarrier.lean:240-245). -/
theorem quadRingSwapHom_quadIdeal_map_le (m : ℕ) :
    (quadIdeal m).map (quadRingSwapHom m).toRingEquiv.toRingHom ≤ quadIdeal m := by
  show Ideal.map _ (Ideal.span (quadFormSet m)) ≤ quadIdeal m
  rw [Ideal.map_span, Ideal.span_le]
  rintro _ ⟨p, hp, rfl⟩
  exact Ideal.subset_span (quadRingSwapHom_mem_quadFormSet m hp)

/-- The elementwise invariance: the swap preserves the split-quadric ideal
(`lineRename_mem_crossIdeal`, GSTFiniteLineWorldCarrier.lean:248-253). -/
theorem quadRingSwapHom_mem_quadIdeal (m : ℕ) {p : quadRing m}
    (hp : p ∈ quadIdeal m) : quadRingSwapHom m p ∈ quadIdeal m := by
  have h : quadRingSwapHom m p ∈
      (quadIdeal m).map (quadRingSwapHom m).toRingEquiv.toRingHom :=
    Ideal.mem_map_of_mem (quadRingSwapHom m).toRingEquiv.toRingHom hp
  exact quadRingSwapHom_quadIdeal_map_le m h

/-! ## §3 The descent to the split-quadric quotient -/

/-- **THE SWAP PRECOMPOSED WITH THE QUOTIENT MAP** (`lineRotateLift₀`,
GSTFiniteLineWorldCarrier.lean:276-277). -/
def quadQuotientSwapLift₀ (m : ℕ) : quadRing m →ₐ[ℂ] quadQuotient m :=
  (quadQuotientMap m).comp (quadRingSwapHom m).toAlgHom

/-- **THE DESCENDED SWAP** — the universal property of the quotient algebra
(`Ideal.Quotient.liftₐ`; the `lineRotateHom` pattern,
GSTFiniteLineWorldCarrier.lean:285-288). -/
def quadQuotientSwapLift (m : ℕ) : quadQuotient m →ₐ[ℂ] quadQuotient m :=
  Ideal.Quotient.liftₐ (quadIdeal m) (quadQuotientSwapLift₀ m)
    (fun p hp => (quadQuotientMap_eq_zero_iff m (quadRingSwapHom m p)).mpr
      (quadRingSwapHom_mem_quadIdeal m hp))

/-- The computation rule on quotient classes (`lineRotateHom_mk`,
GSTFiniteLineWorldCarrier.lean:291-292). -/
theorem quadQuotientSwapLift_mk (m : ℕ) (t : quadRing m) :
    quadQuotientSwapLift m (quadQuotientMap m t) =
      quadQuotientMap m (quadRingSwapHom m t) := rfl

/-- **THE QUOTIENT-MAP SQUARE** (hom form; `lineRotateHom_comp_map`,
GSTFiniteLineWorldCarrier.lean:294-296). -/
theorem quadQuotientSwapLift_comp_map (m : ℕ) :
    (quadQuotientSwapLift m).comp (quadQuotientMap m) = quadQuotientSwapLift₀ m :=
  Ideal.Quotient.liftₐ_comp (quadIdeal m) (quadQuotientSwapLift₀ m) _

/-- **THE INVOLUTION LAW AT THE QUOTIENT LEVEL** — pointwise, through the
surjectivity of the quotient map (`quadQuotientMap_surjective`,
GSTQuadricRing.lean:177-184) and the ring-level square law. -/
theorem quadQuotientSwapLift_sq_apply (m : ℕ) (x : quadQuotient m) :
    quadQuotientSwapLift m (quadQuotientSwapLift m x) = x := by
  obtain ⟨t, rfl⟩ := quadQuotientMap_surjective m x
  rw [quadQuotientSwapLift_mk, quadQuotientSwapLift_mk, quadRingSwapHom_sq]

/-- **THE DESCENDED SWAP AS A RING AUTOMORPHISM** of the split-quadric
quotient: the descended algebra homomorphism as a `RingEquiv` (the inverse
function is the swap itself — the involution law). -/
noncomputable def quadQuotientSwapHom (m : ℕ) : quadQuotient m ≃+* quadQuotient m where
  toFun := ⇑(quadQuotientSwapLift m)
  invFun := ⇑(quadQuotientSwapLift m)
  left_inv := quadQuotientSwapLift_sq_apply m
  right_inv := quadQuotientSwapLift_sq_apply m
  map_mul' := fun a b => map_mul (quadQuotientSwapLift m) a b
  map_add' := fun a b => map_add (quadQuotientSwapLift m) a b

/-- The ring automorphism is the descended algebra homomorphism. -/
theorem quadQuotientSwapHom_apply (m : ℕ) (x : quadQuotient m) :
    quadQuotientSwapHom m x = quadQuotientSwapLift m x := rfl

/-- **THE COMPATIBILITY RECEIPT** — the quotient-map square commutes:
`σ (class t) = class (σ t)`. -/
theorem quadQuotientSwapHom_mk (m : ℕ) (t : quadRing m) :
    quadQuotientSwapHom m (quadQuotientMap m t) =
      quadQuotientMap m (quadRingSwapHom m t) := rfl

/-- **THE INVOLUTION LAW**: the descended ring automorphism squares to the
identity. -/
theorem quadQuotientSwapHom_sq_apply (m : ℕ) (x : quadQuotient m) :
    quadQuotientSwapHom m (quadQuotientSwapHom m x) = x := by
  rw [quadQuotientSwapHom_apply, quadQuotientSwapHom_apply]
  exact quadQuotientSwapLift_sq_apply m x

/-! ## §4 The graded swap -/

/-- **THE GRADEDNESS RECEIPT** — the descended automorphism preserves each
graded piece `quadGrading m n` (via `mem_quadGrading`,
GSTQuadricRing.lean:200-205). -/
theorem quadGradingSwapHomogeneous (m : ℕ) (n : ℕ) {x : quadQuotient m}
    (hx : x ∈ quadGrading m n) : quadQuotientSwapHom m x ∈ quadGrading m n := by
  obtain ⟨t, ht, hxt⟩ := (mem_quadGrading m n x).mp hx
  subst hxt
  rw [quadQuotientSwapHom_mk]
  exact quadQuotientMap_mem_quadGrading m n (quadRingSwapHom m t)
    (quadRingSwapHom_mem_homogeneousSubmodule m n t ht)

/-- **THE GRADED SWAP** — the descended swap as a graded ring homomorphism
(the `lineRotateGraded` pattern, GSTFiniteLineWorldCarrier.lean:404-412). -/
noncomputable def quadSwapGraded (m : ℕ) : quadGrading m →+*ᵍ quadGrading m where
  toRingHom := (quadQuotientSwapLift m).toRingHom
  map_mem := fun {i x} hx => by
    obtain ⟨t, ht, hxt⟩ := (mem_quadGrading m i x).mp hx
    subst hxt
    show quadQuotientSwapLift m (quadQuotientMap m t) ∈ quadGrading m i
    rw [quadQuotientSwapLift_mk]
    exact quadQuotientMap_mem_quadGrading m i (quadRingSwapHom m t)
      (quadRingSwapHom_mem_homogeneousSubmodule m i t ht)

/-- The graded swap is the descended ring automorphism. -/
theorem quadSwapGraded_apply (m : ℕ) (x : quadQuotient m) :
    quadSwapGraded m x = quadQuotientSwapHom m x := rfl

/-- **THE INVOLUTION LAW AT THE GRADED-RING LEVEL**
(`lineRotateGraded_comp_inv`, GSTFiniteLineWorldCarrier.lean:427-432). -/
theorem quadSwapGraded_sq (m : ℕ) :
    (quadSwapGraded m).comp (quadSwapGraded m) = GradedRingHom.id (quadGrading m) := by
  ext x
  show quadQuotientSwapLift m (quadQuotientSwapLift m x) = x
  exact quadQuotientSwapLift_sq_apply m x

/-- The graded swap is surjective (`lineRotateInvGraded_surjective`,
GSTFiniteLineWorldCarrier.lean:445-451). -/
theorem quadSwapGraded_surjective (m : ℕ) :
    Function.Surjective (quadSwapGraded m).toRingHom := by
  intro z
  refine ⟨quadSwapGraded m z, ?_⟩
  show quadSwapGraded m (quadSwapGraded m z) = z
  rw [← GradedRingHom.comp_apply, quadSwapGraded_sq, GradedRingHom.id_apply]

/-- **THE IRRELEVANT-IDEAL HYPOTHESIS** for the swap's `Proj.map`
(`lineRotate_irrelevant_le`, GSTFiniteLineWorldCarrier.lean:469-489). -/
theorem quadSwap_irrelevant_le (m : ℕ) :
    HomogeneousIdeal.irrelevant (quadGrading m) ≤
      HomogeneousIdeal.map (quadSwapGraded m)
        (HomogeneousIdeal.irrelevant (quadGrading m)) := by
  rw [SetLike.le_def]
  intro y hy
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hy
  have hsurj : Function.Surjective (quadSwapGraded m).toRingHom :=
    quadSwapGraded_surjective m
  show y ∈ Ideal.map (quadSwapGraded m).toRingHom
    (HomogeneousIdeal.irrelevant (quadGrading m)).toIdeal
  refine (Ideal.mem_map_iff_of_surjective _ hsurj).mpr
    ⟨quadSwapGraded m y, ?_, ?_⟩
  · show quadSwapGraded m y ∈ HomogeneousIdeal.irrelevant (quadGrading m)
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
      ← GradedRingHom.map_directSumDecompose, ← GradedRing.proj_apply, hy]
    exact map_zero _
  · show quadSwapGraded m (quadSwapGraded m y) = y
    rw [← GradedRingHom.comp_apply, quadSwapGraded_sq, GradedRingHom.id_apply]

/-- **THE SWAP FIXES THE CONSTANTS** — the degree-zero restriction of the
graded swap is the identity on the algebra map (the
`lineRotateGraded_gradedZero_algebraMap` twin, GSTFiniteLineOverBase.lean:266-276). -/
theorem quadSwapGraded_gradedZero_algebraMap (m : ℕ) :
    (GSTFiniteLineOverBase.gradedZeroHom (quadSwapGraded m)).comp
        (algebraMap ℂ (quadGrading m 0)) =
      algebraMap ℂ (quadGrading m 0) := by
  ext c
  have hb : quadQuotientSwapLift m
      ((algebraMap ℂ (quadGrading m 0) c : quadQuotient m)) =
      ((algebraMap ℂ (quadGrading m 0) c : quadQuotient m)) := by
    rw [SetLike.GradeZero.coe_algebraMap (quadGrading m) c]
    exact (quadQuotientSwapLift m).commutes c
  exact hb

/-! ## §5 The scheme level: the ruling involution -/

/-- **THE TRANSPORT BRIDGE for `Proj.map`** — the private `map_id_of_eq` of
GSTFiniteLineWorldCarrier.lean:535-542, verbatim: the dependent second
argument of `Proj.map` (whose type mentions `f`) is transported by `subst`,
and the result is closed by `Proj.map_id`. -/
private theorem map_id_of_eq {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜] {f : 𝒜 →+*ᵍ 𝒜}
    (h : f = GradedRingHom.id 𝒜)
    (hf : HomogeneousIdeal.irrelevant 𝒜 ≤
      HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜)) :
    Proj.map f hf = 𝟙 (Proj 𝒜) := by
  subst h
  exact Proj.map_id

/-- **THE OVER-BASE SQUARE OF THE RULING INVOLUTION** — the Proj map of the
graded swap commutes with the quadric structure map (the
`finiteLineCycle_over_base` twin, GSTFiniteLineOverBase.lean:308-320, at
the quadric grading as `quadricEmbedding_over_base`, GSTQuadricWorld.lean:93-107):
the definitional `show`, the associativity regroup, the GENERAL pin lemma
`Proj_map_comp_toSpecZero` (GSTFiniteLineOverBase.lean:165-170), the
`Spec.map` fusion, and the constants triangle. -/
theorem quadricRulingInvolution_over_base (m : ℕ) :
    Proj.map (quadSwapGraded m) (quadSwap_irrelevant_le m) ≫ quadricStructureMap m =
      quadricStructureMap m := by
  show Proj.map (quadSwapGraded m) (quadSwap_irrelevant_le m) ≫
      (Proj.toSpecZero (quadGrading m) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (quadGrading m 0)))) =
    Proj.toSpecZero (quadGrading m) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (quadGrading m 0)))
  rw [← CategoryTheory.Category.assoc,
    GSTFiniteLineOverBase.Proj_map_comp_toSpecZero (quadSwapGraded m)
      (quadSwap_irrelevant_le m),
    CategoryTheory.Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    quadSwapGraded_gradedZero_algebraMap m]

/-- **THE INVOLUTION LAW AT THE SCHEME LEVEL** — `← Proj.map_comp` reduces
the composite to the Proj map of the graded square law, and `map_id_of_eq`
transports it to `𝟙` (the composition goals of `finiteLineCycle_isIso`,
GSTFiniteLineWorldCarrier.lean:550-556). -/
theorem quadricRulingInvolution_hom_sq (m : ℕ) :
    Proj.map (quadSwapGraded m) (quadSwap_irrelevant_le m) ≫
        Proj.map (quadSwapGraded m) (quadSwap_irrelevant_le m) =
      𝟙 (quadricScheme m) := by
  rw [← Proj.map_comp]
  exact map_id_of_eq (quadSwapGraded_sq m) _

/-- **THE RULING INVOLUTION OF THE QUADRIC WORLD** — the geometric swap of
the two rulings: the `Proj.map` of the graded swap (the `finiteLineCycle`
pattern, GSTFiniteLineWorldCarrier.lean:515-517), packaged as a
complex-scheme endomorphism of the genuine quadric world
(`ComplexSchemeEndomorphism`, GSTClassicalHodgeAnalytificationFunctoriality.lean:36-39). -/
noncomputable def quadricRulingInvolution (m : ℕ) :
    ComplexSchemeEndomorphism (quadricWorld m) where
  hom := Proj.map (quadSwapGraded m) (quadSwap_irrelevant_le m)
  over_base := quadricRulingInvolution_over_base m

/-- **THE INVOLUTION LAW**: the ruling involution squares to the identity
(the hom-level form). -/
theorem quadricRulingInvolution_sq (m : ℕ) :
    (quadricRulingInvolution m).hom ≫ (quadricRulingInvolution m).hom =
      𝟙 (quadricWorld m).X :=
  quadricRulingInvolution_hom_sq m

/-- **THE RULING INVOLUTION IS AN ISOMORPHISM** (the `finiteLineCycle_isIso`
pattern, GSTFiniteLineWorldCarrier.lean:550-556). -/
theorem quadricRulingInvolution_isIso (m : ℕ) : IsIso (quadricRulingInvolution m).hom :=
  ⟨(quadricRulingInvolution m).hom, quadricRulingInvolution_hom_sq m,
    quadricRulingInvolution_hom_sq m⟩

/-! ## Receipts -/

#check quadSwapEquiv_symm
#check quadRingSwapHom_X_val
#check quadRingSwapHom_quadricForm
#check quadQuotientSwapHom
#check quadQuotientSwapHom_mk
#check quadGradingSwapHomogeneous
#check quadSwapGraded_sq
#check quadSwap_irrelevant_le
#check quadricRulingInvolution
#check quadricRulingInvolution_sq
#check quadricRulingInvolution_isIso

#print axioms quadSwapEquiv_symm
#print axioms quadRingSwapHom_quadricForm
#print axioms quadQuotientSwapHom_sq_apply
#print axioms quadGradingSwapHomogeneous
#print axioms quadSwap_irrelevant_le
#print axioms quadricRulingInvolution
#print axioms quadricRulingInvolution_sq
#print axioms quadricRulingInvolution_isIso

end GSTQuadricRulingInvolution

end

/-! ## DRAFT STATUS

FARM-W (GATE W): the ruling-swap word's geometric carrier.  The coordinate
involution `X j ↦ X (2m+1-j)` of the split quadric preserves the
hyperbolic form (pairwise), descends to the split-quadric quotient as a
degree-preserving ring automorphism squaring to the identity, and induces
— through `Proj.map` and the GENERAL over-base machinery of
`GSTFiniteLineOverBase` — a complex-scheme endomorphism of `quadricWorld m`
over `Spec ℂ` whose square is the identity.  No `sorry`, no new axioms, no
`native_decide`; the GitHub CI lane owns the kernel check (repo law). -/
