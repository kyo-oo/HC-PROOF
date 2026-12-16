import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GSTAmbientSubspaceSource
import GSTFiniteLineOverBase

/-!
# WAVE 14 — LANE 14-c: THE AMBIENT COORDINATE-SWAP ENDOMORPHISM

The concrete non-identity endomorphism of every ambient projective world
`projectiveWorld n`, the named third strike of the wave-14 round record
(`research/proof-assembly/wave14/ROUND.md`, named next strikes 3): the
`quadricRulingInvolution` recipe (`GSTQuadricRulingInvolution.lean`)
transposed to the bare ambient homogeneous coordinate ring through
`MvPolynomial.renameEquiv` on `Fin (n + 1)` — no quotient, no form.

THE MODULE:

* **§1 THE INDEX REVERSAL** — `ambientSwapEquiv n : a ↦ n - a`, an
  involution of `Fin (n + 1)` (the `quadSwapEquiv` pattern with the quadric's
  `2m + 1` replaced by the ambient `n`; pure index arithmetic, `omega`).
* **§2 THE RING REVERSAL** — `ambientRingSwap n := renameEquiv` of the index
  reversal: a ℂ-algebra automorphism of the ambient homogeneous coordinate
  ring whose `X`-rule is `X a ↦ X (n - a)` (the `quadRingSwapHom` pattern;
  the involution law by `rename_rename` + `rename_id_apply`), preserving every
  homogeneous component (`IsHomogeneous.rename_isHomogeneous`).
* **§3 THE GRADED REVERSAL** — `ambientSwapGraded n : ProjectiveGrading n →+*ᵍ
  ProjectiveGrading n`, the flat `GradedRingHom` (the `lineGradedQuotientHom`
  constructor pattern, raw-side membership), with the graded square law, the
  surjectivity receipt, the irrelevant-ideal hypothesis for `Proj.map`
  (the `quadSwap_irrelevant_le` pattern verbatim), and the constants triangle
  (`gradedZeroHom` fixes the algebra map — the `lineRotateGraded_
  gradedZero_algebraMap` twin).
* **§4 THE SCHEME ENDOMORPHISM** — `ambientCoordinateSwap n :
  ComplexSchemeEndomorphism (projectiveWorld n)`: the `Proj.map` of the
  graded reversal, over base by the `finiteLineCycle_over_base` cascade (the
  GENERAL pin lemma `Proj_map_comp_toSpecZero`), squaring to the identity
  (the `map_id_of_eq` transport), hence an isomorphism.
* **§5 THE POINT-MOVING AND NON-IDENTITY RECEIPTS (the new content).**
  L1 — the point-action receipt `((Proj.map f hf) x).asHomogeneousIdeal =
  x.asHomogeneousIdeal.comap f`, the `rfl` show-bridge of the twin lanes
  (`GSTQuadricRulingPointSwap.lean:164-168`).  L2 — the ideal exchange: the
  comap of the leading hyperplane ideal `span{X_0}` under the graded
  reversal IS the tail hyperplane ideal `span{X_n}` (two span receipts +
  the involution roundtrip — the `quadricRulingIdealA_comap_swap` pattern).
  L3 — the point receipt: the swap carries the honest codimension-1 subspace
  point `subspacePoint n 1` (lane 14-b's green point) to the point with the
  tail hyperplane ideal, which is NOT that point (`X_0 ∈ span{X_0}` but
  `X_0 ∉ span{X_n}`, the evaluation receipt at the point family killing
  `X_n`), and therefore **the coordinate swap is NOT the identity** — the
  first non-identity endomorphism receipt of the corpus.
* **§6 THE CONCRETE GRAPH-LETTER ROW** — `ambientSwapLetter inp n p`, the
  realized closed correspondence of the canonical genuine family given by
  the coordinate swap's graph (`canonicalGraphLetter`), Hodge-compatible at
  the ambient chart under the wave-9 pure-(p,p) bigrading premise by the
  lane-14-a free-compat row (`canonical_ambient_graphLetter_hodgeCompatible`).
  This is the concrete non-diagonal letter family feeding the non-scalar
  front of the rank-≥ 2 supply (wave-13's diagonal classification); the
  fold-spanning and non-scalarity themselves remain the open supply frontier
  and are NOT claimed here.

Honesty ledger: every statement is proved unconditionally. No `sorry`, no
new axioms, no `native_decide`, no placeholder tokens, no kernel-bridging
tactics. The GitHub CI lane owns the kernel check (repo law: no local Lean).
-/

set_option maxHeartbeats 200000000
set_option maxRecDepth 1000000

universe u

noncomputable section

open AlgebraicGeometry
open CategoryTheory
open scoped DirectSum
open GSTProjectiveOverC
open GSTProjectiveHodgeBigrading
open GSTClassicalHodgeAnalytificationFunctoriality
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTCanonicalGenuineFamily
open GSTAmbientRankOneClosure
open GSTAmbientSubspaceSource
open GSTFiniteLineOverBase
open MvPolynomial

-- The ambient-grading GradedRing instance is provisioned LOCALLY in
-- GSTProjectiveOverC (its `attribute [local instance]` does not export);
-- every carrier file re-provisions it — the same discipline.
attribute [local instance] MvPolynomial.gradedAlgebra

namespace GSTAmbientCoordinateSwap

/-! ## §1 The index reversal on `Fin (n + 1)` -/

/-- **THE REVERSAL FUNCTION** `a ↦ n - a` on `Fin (n + 1)` (the
`quadSwapFn` pattern, `GSTQuadricRulingInvolution.lean:72-73`). -/
def ambientSwapFn (n : ℕ) : Fin (n + 1) → Fin (n + 1) :=
  fun a => ⟨n - a.val, by omega⟩

/-- The value bridge (the reversal applied). -/
theorem ambientSwapFn_val (n : ℕ) (a : Fin (n + 1)) :
    (ambientSwapFn n a).val = n - a.val := rfl

/-- **THE INVOLUTION LAW AT THE INDEX LEVEL** (the `quadSwapFn_sq`
pattern, `GSTQuadricRulingInvolution.lean:81-85`; pure `omega`). -/
theorem ambientSwapFn_sq (n : ℕ) (a : Fin (n + 1)) :
    ambientSwapFn n (ambientSwapFn n a) = a := by
  apply Fin.ext
  show n - (n - a.val) = a.val
  omega

/-- **THE INDEX REVERSAL** `σ : a ↦ n - a` (the `quadSwapEquiv` pattern,
`GSTQuadricRulingInvolution.lean:89-93`). -/
def ambientSwapEquiv (n : ℕ) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun := ambientSwapFn n
  invFun := ambientSwapFn n
  left_inv := ambientSwapFn_sq n
  right_inv := ambientSwapFn_sq n

/-- The value bridge: `(σ a).val = n - a`. -/
theorem ambientSwapEquiv_val (n : ℕ) (a : Fin (n + 1)) :
    (ambientSwapEquiv n a).val = n - a.val :=
  ambientSwapFn_val n a

/-- **THE INVOLUTION LAW** `σ ∘ σ = id` (the `quadSwapEquiv_sq` pattern,
`GSTQuadricRulingInvolution.lean:102-104`). -/
theorem ambientSwapEquiv_sq (n : ℕ) (a : Fin (n + 1)) :
    ambientSwapEquiv n (ambientSwapEquiv n a) = a :=
  ambientSwapFn_sq n a

/-- The symm of the reversal is the reversal itself (pointwise). -/
theorem ambientSwapEquiv_symm_apply (n : ℕ) (a : Fin (n + 1)) :
    (ambientSwapEquiv n).symm a = ambientSwapEquiv n a := by
  calc (ambientSwapEquiv n).symm a
      = (ambientSwapEquiv n).symm (ambientSwapEquiv n (ambientSwapEquiv n a)) := by
        rw [ambientSwapEquiv_sq]
    _ = ambientSwapEquiv n a := (ambientSwapEquiv n).symm_apply_apply _

/-- **THE REVERSAL IS ITS OWN INVERSE** (the `Equiv.ext` route, the
`quadSwapEquiv_symm` pattern, `GSTQuadricRulingInvolution.lean:116-119`). -/
theorem ambientSwapEquiv_symm (n : ℕ) :
    (ambientSwapEquiv n).symm = ambientSwapEquiv n := by
  apply Equiv.ext
  intro a
  exact ambientSwapEquiv_symm_apply n a

/-! ## §2 The ring reversal on the ambient homogeneous coordinate ring -/

/-- **THE COORDINATE-RING REVERSAL** — `renameEquiv` of the index reversal
(the `quadRingSwapHom` pattern, `GSTQuadricRulingInvolution.lean:142-143`).
A ℂ-algebra automorphism of the ambient homogeneous coordinate ring. -/
def ambientRingSwap (n : ℕ) : subspaceRing n ≃ₐ[ℂ] subspaceRing n :=
  MvPolynomial.renameEquiv ℂ (ambientSwapEquiv n)

/-- The application bridge (the `quadRingSwapHom_apply` pattern,
`GSTQuadricRulingInvolution.lean:147-149`). -/
theorem ambientRingSwap_apply (n : ℕ) (p : subspaceRing n) :
    ambientRingSwap n p = MvPolynomial.rename ⇑(ambientSwapEquiv n) p :=
  MvPolynomial.renameEquiv_apply ℂ (ambientSwapEquiv n) p

/-- **THE `X`-RULE** `σ (X j) = X (σ j)` (the `quadRingSwapHom_X` pattern,
`GSTQuadricRulingInvolution.lean:153-155`). -/
theorem ambientRingSwap_X (n : ℕ) (j : Fin (n + 1)) :
    ambientRingSwap n (X j : subspaceRing n) = X (ambientSwapEquiv n j) := by
  rw [ambientRingSwap_apply, rename_X]

/-- **THE `X`-RULE, EXPLICIT FORM** `σ (X j) = X (n - j)` — the literal
ambient coordinate reversal. -/
theorem ambientRingSwap_X_val (n : ℕ) (j : Fin (n + 1)) :
    ambientRingSwap n (X j : subspaceRing n) =
      X (Fin.mk (n - j.val) (by omega)) := by
  rw [ambientRingSwap_X]
  apply congrArg
  apply Fin.ext
  rfl

/-- **THE INVOLUTION LAW AT THE RING LEVEL** (the `quadRingSwapHom_sq`
pattern, `GSTQuadricRulingInvolution.lean:170-175`). -/
theorem ambientRingSwap_sq (n : ℕ) (t : subspaceRing n) :
    ambientRingSwap n (ambientRingSwap n t) = t := by
  have hcomp : (⇑(ambientSwapEquiv n)) ∘ ⇑(ambientSwapEquiv n) = id :=
    funext (ambientSwapEquiv_sq n)
  rw [ambientRingSwap_apply, ambientRingSwap_apply, rename_rename, hcomp,
    rename_id_apply]

/-- **DEGREE PRESERVATION** (the `quadRingSwapHom_mem_homogeneousSubmodule`
pattern, `GSTQuadricRulingInvolution.lean:193-199`). -/
theorem ambientRingSwap_mem_homogeneousSubmodule (n : ℕ) (k : ℕ)
    (t : subspaceRing n)
    (ht : t ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ k) :
    ambientRingSwap n t ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ k := by
  rw [ambientRingSwap_apply]
  exact (mem_homogeneousSubmodule _ _).mpr
    (IsHomogeneous.rename_isHomogeneous
      ((mem_homogeneousSubmodule _ _).mp ht))

/-! ## §3 The graded reversal -/

/-- **THE GRADED REVERSAL** — the flat `GradedRingHom` of the ring reversal
on the ambient grading (the raw-side membership of the
`lineGradedQuotientHom` constructor pattern,
`GSTFiniteLineWorldCarrier.lean:596-599`). -/
noncomputable def ambientSwapGraded (n : ℕ) :
    ProjectiveGrading n →+*ᵍ ProjectiveGrading n where
  toRingHom := (ambientRingSwap n).toRingHom
  map_mem := fun {_ x} hx => ambientRingSwap_mem_homogeneousSubmodule n _ x hx

/-- The graded reversal is the ring reversal. -/
theorem ambientSwapGraded_apply (n : ℕ) (x : subspaceRing n) :
    ambientSwapGraded n x = ambientRingSwap n x := rfl

/-- **THE GRADED `X`-RULE** `σ (X a) = X (σ a)` — through the ring-level
`X`-rule over the definitional graded coe (the show-bridge discipline of
`quadSwapGraded_X`, `GSTQuadricRulingPointSwap.lean:75-79`). -/
theorem ambientSwapGraded_X (n : ℕ) (a : Fin (n + 1)) :
    ambientSwapGraded n (X a : subspaceRing n) = X (ambientSwapEquiv n a) := by
  show ambientRingSwap n (X a : subspaceRing n) = _
  rw [ambientRingSwap_X]

/-- **THE INVOLUTION LAW AT THE GRADED LEVEL** (the `quadSwapGraded_sq`
pattern, `GSTQuadricRulingInvolution.lean:322-326`). -/
theorem ambientSwapGraded_sq (n : ℕ) :
    (ambientSwapGraded n).comp (ambientSwapGraded n) =
      GradedRingHom.id (ProjectiveGrading n) := by
  refine GradedRingHom.ext fun x => ?_
  rw [GradedRingHom.comp_apply, GradedRingHom.id_apply,
    ambientSwapGraded_apply, ambientSwapGraded_apply]
  exact ambientRingSwap_sq n x

/-- **THE GRADED REVERSAL IS SURJECTIVE** (the `quadSwapGraded_surjective`
pattern, `GSTQuadricRulingInvolution.lean:330-335`). -/
theorem ambientSwapGraded_surjective (n : ℕ) :
    Function.Surjective (ambientSwapGraded n).toRingHom := by
  intro z
  refine ⟨ambientSwapGraded n z, ?_⟩
  show ambientSwapGraded n (ambientSwapGraded n z) = z
  rw [← GradedRingHom.comp_apply, ambientSwapGraded_sq, GradedRingHom.id_apply]

/-- **THE IRRELEVANT-IDEAL HYPOTHESIS** for the reversal's `Proj.map`
(the `quadSwap_irrelevant_le` pattern verbatim,
`GSTQuadricRulingInvolution.lean:339-357`). -/
theorem ambientSwap_irrelevant_le (n : ℕ) :
    HomogeneousIdeal.irrelevant (ProjectiveGrading n) ≤
      HomogeneousIdeal.map (ambientSwapGraded n)
        (HomogeneousIdeal.irrelevant (ProjectiveGrading n)) := by
  rw [SetLike.le_def]
  intro y hy
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hy
  have hsurj : Function.Surjective (ambientSwapGraded n).toRingHom :=
    ambientSwapGraded_surjective n
  show y ∈ Ideal.map (ambientSwapGraded n).toRingHom
    (HomogeneousIdeal.irrelevant (ProjectiveGrading n)).toIdeal
  refine (Ideal.mem_map_iff_of_surjective _ hsurj).mpr
    ⟨ambientSwapGraded n y, ?_, ?_⟩
  · show ambientSwapGraded n y ∈ HomogeneousIdeal.irrelevant (ProjectiveGrading n)
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
      ← GradedRingHom.map_directSumDecompose, ← GradedRing.proj_apply, hy]
    exact map_zero _
  · show ambientSwapGraded n (ambientSwapGraded n y) = y
    rw [← GradedRingHom.comp_apply, ambientSwapGraded_sq, GradedRingHom.id_apply]

/-- **THE REVERSAL FIXES THE CONSTANTS** — the degree-zero restriction of
the graded reversal is the identity on the algebra map (the
`quadSwapGraded_gradedZero_algebraMap` twin,
`GSTQuadricRulingInvolution.lean:362-372`). -/
theorem ambientSwapGraded_gradedZero_algebraMap (n : ℕ) :
    (gradedZeroHom (ambientSwapGraded n)).comp
        (algebraMap ℂ (ProjectiveGrading n 0)) =
      algebraMap ℂ (ProjectiveGrading n 0) := by
  refine RingHom.ext fun c => ?_
  have hb : ambientRingSwap n
      ((algebraMap ℂ (ProjectiveGrading n 0) c : subspaceRing n)) =
      ((algebraMap ℂ (ProjectiveGrading n 0) c : subspaceRing n)) := by
    rw [SetLike.GradeZero.coe_algebraMap (ProjectiveGrading n) c]
    exact (ambientRingSwap n).commutes c
  exact Subtype.ext hb

/-! ## §4 The scheme endomorphism of the ambient projective world -/

/-- **THE TRANSPORT BRIDGE for `Proj.map`** — the private `map_id_of_eq` of
`GSTQuadricRulingInvolution.lean:380-387`, verbatim: the dependent second
argument of `Proj.map` is transported by `subst`, and the result is closed
by `Proj.map_id`. -/
private theorem map_id_of_eq {A σ : Type u} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜] {f : 𝒜 →+*ᵍ 𝒜}
    (h : f = GradedRingHom.id 𝒜)
    (hf : HomogeneousIdeal.irrelevant 𝒜 ≤
      HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant 𝒜)) :
    Proj.map f hf = 𝟙 (Proj 𝒜) := by
  subst h
  exact Proj.map_id

/-- **THE OVER-BASE SQUARE OF THE COORDINATE SWAP** — the `Proj.map` of
the graded reversal commutes with the ambient structure map (the
`finiteLineCycle_over_base` twin, `GSTFiniteLineOverBase.lean:308-320`, at
the ambient grading where source and target coincide): the definitional
`show`, the associativity regroup, the GENERAL pin lemma
`Proj_map_comp_toSpecZero`, the `Spec.map` fusion, and the constants
triangle. -/
theorem ambientSwap_over_base (n : ℕ) :
    Proj.map (ambientSwapGraded n) (ambientSwap_irrelevant_le n) ≫
      projectiveSpaceToBase n = projectiveSpaceToBase n := by
  show Proj.map (ambientSwapGraded n) (ambientSwap_irrelevant_le n) ≫
      (Proj.toSpecZero (ProjectiveGrading n) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (ProjectiveGrading n 0)))) =
    Proj.toSpecZero (ProjectiveGrading n) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (ProjectiveGrading n 0)))
  rw [← CategoryTheory.Category.assoc,
    Proj_map_comp_toSpecZero (ambientSwapGraded n)
      (ambientSwap_irrelevant_le n),
    CategoryTheory.Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ambientSwapGraded_gradedZero_algebraMap n]

/-- **THE INVOLUTION LAW AT THE SCHEME LEVEL** — `← Proj.map_comp` reduces
the composite to the Proj map of the graded square law, and `map_id_of_eq`
transports it to `𝟙` (the `quadricRulingInvolution_hom_sq` twin,
`GSTQuadricRulingInvolution.lean:415-420`). -/
theorem ambientSwap_hom_sq (n : ℕ) :
    Proj.map (ambientSwapGraded n) (ambientSwap_irrelevant_le n) ≫
        Proj.map (ambientSwapGraded n) (ambientSwap_irrelevant_le n) =
      𝟙 (projectiveSpace n) := by
  rw [← Proj.map_comp]
  exact map_id_of_eq (ambientSwapGraded_sq n) _

/-- **THE AMBIENT COORDINATE SWAP** — the reversal `X a ↦ X (n - a)` of
the ambient projective world: the `Proj.map` of the graded reversal
(the `quadricRulingInvolution` pattern,
`GSTQuadricRulingInvolution.lean:427-430`), packaged as a complex-scheme
endomorphism of the ambient world. -/
noncomputable def ambientCoordinateSwap (n : ℕ) :
    ComplexSchemeEndomorphism (projectiveWorld n) where
  hom := Proj.map (ambientSwapGraded n) (ambientSwap_irrelevant_le n)
  over_base := ambientSwap_over_base n

/-- **THE INVOLUTION LAW**: the coordinate swap squares to the identity
(hom-level form). -/
theorem ambientCoordinateSwap_sq (n : ℕ) :
    (ambientCoordinateSwap n).hom ≫ (ambientCoordinateSwap n).hom =
      𝟙 (projectiveWorld n).X :=
  ambientSwap_hom_sq n

/-- **THE COORDINATE SWAP IS AN ISOMORPHISM** (the
`quadricRulingInvolution_isIso` pattern,
`GSTQuadricRulingInvolution.lean:441-443`). -/
theorem ambientCoordinateSwap_isIso (n : ℕ) :
    IsIso (ambientCoordinateSwap n).hom :=
  ⟨(ambientCoordinateSwap n).hom, ambientSwap_hom_sq n, ambientSwap_hom_sq n⟩

/-! ## §5 The point-moving and non-identity receipts -/

/-- The graded `X`-rule at the zero coordinate: the reversal carries
`X_0` to `X_n`. -/
theorem ambientSwapGraded_X_zero (n : ℕ) :
    ambientSwapGraded n (X ⟨0, by omega⟩ : subspaceRing n) =
      X (⟨n, by omega⟩ : Fin (n + 1)) := by
  rw [ambientSwapGraded_X]
  apply congrArg
  apply Fin.ext
  rfl

/-- The graded `X`-rule at the last coordinate: the reversal carries
`X_n` back to `X_0`. -/
theorem ambientSwapGraded_X_last (n : ℕ) :
    ambientSwapGraded n (X ⟨n, by omega⟩ : subspaceRing n) =
      X (⟨0, by omega⟩ : Fin (n + 1)) := by
  rw [ambientSwapGraded_X]
  apply congrArg
  apply Fin.ext
  show n - n = 0
  omega

/-- **THE TAIL HYPERPLANE IDEAL** `span{X_n}` — the reversal's image ideal
of the leading hyperplane ideal `span{X_0}`. -/
def tailIdeal (n : ℕ) : Ideal (subspaceRing n) :=
  Ideal.span {(X ⟨n, by omega⟩ : subspaceRing n)}

/-- **L1 — THE POINT-ACTION RECEIPT AT THE IDEAL LEVEL.**  Applying the
coordinate swap to a point takes the point's homogeneous ideal to its comap
under the graded reversal (the show-bridge `rfl` of the twin lanes:
`quadricRulingInvolution_apply_ideal`,
`GSTQuadricRulingPointSwap.lean:164-168`; the `hom` field IS the
`Proj.map`, the projection of the constructor). -/
theorem ambientCoordinateSwap_apply_ideal (n : ℕ) (x : projectiveSpace n) :
    ((ambientCoordinateSwap n).hom x).asHomogeneousIdeal =
      x.asHomogeneousIdeal.comap (ambientSwapGraded n) :=
  show ((Proj.map (ambientSwapGraded n) (ambientSwap_irrelevant_le n)) x).asHomogeneousIdeal
      = x.asHomogeneousIdeal.comap (ambientSwapGraded n) from rfl

/-- **THE FIRST SPAN RECEIPT** — the tail generator `X_n` comaps into the
leading hyperplane ideal: the reversal carries `X_n` to `X_0`, a generator
of the leading ideal (the `quadSideIdealB_le_comap` pattern with the
lane-14-b generator membership `mem_subspaceIdeal_of_var`;
`GSTQuadricRulingPointSwap.lean:94-109`). -/
theorem tailIdeal_le_comap (n : ℕ) (hn : 1 ≤ n) :
    tailIdeal n ≤
      (subspaceIdeal n 1 hn).comap (ambientSwapGraded n).toRingHom := by
  rw [tailIdeal, Ideal.span_le]
  rintro y hy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  refine (Ideal.mem_comap).mpr ?_
  show ambientSwapGraded n (X ⟨n, by omega⟩ : subspaceRing n) ∈ subspaceIdeal n 1 hn
  rw [ambientSwapGraded_X_last n]
  exact mem_subspaceIdeal_of_var hn (by simp)

/-- **THE SECOND SPAN RECEIPT** — every leading generator `X_0` comaps
into the tail ideal: the reversal carries `X_0` to `X_n`, the tail
generator (the `quadSideIdealA_le_comap` pattern with the Fin-index
`congrArg` transport — never a rewrite on the Fin index,
`GSTQuadricRulingPointSwap.lean:114-129`). -/
theorem subspaceOne_le_comap_tail (n : ℕ) (hn : 1 ≤ n) :
    subspaceIdeal n 1 hn ≤
      (tailIdeal n).comap (ambientSwapGraded n).toRingHom := by
  rw [subspaceIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  refine (Ideal.mem_comap).mpr ?_
  show ambientSwapGraded n (X ⟨i.val, by omega⟩ : subspaceRing n) ∈ tailIdeal n
  rw [ambientSwapGraded_X]
  have he : ambientSwapEquiv n (⟨i.val, by omega⟩ : Fin (n + 1)) =
      (⟨n, by omega⟩ : Fin (n + 1)) := by
    apply Fin.ext
    show n - i.val = n
    have := i.isLt
    omega
  have hX : ((X (ambientSwapEquiv n (⟨i.val, by omega⟩ : Fin (n + 1)))) : subspaceRing n) =
      ((X (⟨n, by omega⟩ : Fin (n + 1))) : subspaceRing n) :=
    congrArg (fun b => (X b : subspaceRing n)) he
  rw [hX, tailIdeal]
  exact Ideal.subset_span (Set.mem_singleton_iff.mpr rfl)

/-- **L2 — THE IDEAL EXCHANGE.**  The comap of the leading hyperplane
ideal under the graded reversal IS the tail hyperplane ideal: ≥ is the
first span receipt verbatim; ≤ is elementwise through the involution
roundtrip (the `quadricRulingIdealA_comap_swap` pattern,
`GSTQuadricRulingPointSwap.lean:140-153`). -/
theorem subspaceOne_comap_swap (n : ℕ) (hn : 1 ≤ n) :
    (subspaceIdeal n 1 hn).comap (ambientSwapGraded n).toRingHom =
      tailIdeal n := by
  apply le_antisymm
  · intro y hy
    rw [Ideal.mem_comap] at hy
    have hround : ambientSwapGraded n (ambientSwapGraded n y) = y := by
      rw [← GradedRingHom.comp_apply, ambientSwapGraded_sq, GradedRingHom.id_apply]
    rw [← hround]
    exact Ideal.mem_comap.mp (subspaceOne_le_comap_tail n hn hy)
  · exact tailIdeal_le_comap n hn

/-- **THE IMAGE-IDEAL RECEIPT** — the swap carries the honest
codimension-1 subspace point (lane 14-b's green `subspacePoint n 1`) to
the point whose homogeneous ideal is the tail hyperplane ideal: L1 composed
with the ideal exchange through the lane-14-b ideal receipt. -/
theorem ambientSwap_subspacePoint_ideal (n : ℕ) (hn : 1 ≤ n) :
    (((ambientCoordinateSwap n).hom (subspacePoint n 1 hn)).asHomogeneousIdeal).toIdeal =
      tailIdeal n := by
  rw [ambientCoordinateSwap_apply_ideal, HomogeneousIdeal.toIdeal_comap,
    subspacePoint_asHomogeneousIdeal_toIdeal]
  exact subspaceOne_comap_swap n hn

/-- **THE NON-MEMBERSHIP RECEIPT** — `X_0` is NOT in the tail hyperplane
ideal: membership would make `X_0` a multiple of `X_n`, but evaluating at
the point family that kills `X_n` and fixes every other coordinate gives
`1 = 0`. -/
theorem X_zero_not_mem_tailIdeal (n : ℕ) (hn : 1 ≤ n) :
    (X ⟨0, by omega⟩ : subspaceRing n) ∉ tailIdeal n := by
  intro hmem
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
  have hv0 : MvPolynomial.eval (fun a : Fin (n + 1) =>
      if a.val = n then (0 : ℂ) else 1)
      (X ⟨0, by omega⟩ : subspaceRing n) = 1 := by
    rw [MvPolynomial.eval_X]
    have hzero : ((⟨0, by omega⟩ : Fin (n + 1)).val) = 0 := rfl
    rw [hzero, if_neg (by omega)]
  have hvn : MvPolynomial.eval (fun a : Fin (n + 1) =>
      if a.val = n then (0 : ℂ) else 1)
      (X ⟨n, by omega⟩ : subspaceRing n) = 0 := by
    rw [MvPolynomial.eval_X]
    have hlast : ((⟨n, by omega⟩ : Fin (n + 1)).val) = n := rfl
    rw [hlast, if_pos rfl]
  have hL := congrArg
    (MvPolynomial.eval (fun a : Fin (n + 1) => if a.val = n then (0 : ℂ) else 1)) hg
  rw [MvPolynomial.eval_mul, hvn, zero_mul] at hL
  rw [hv0] at hL
  exact zero_ne_one hL.symm

/-- **THE IDEAL DISTINCTION** — the tail hyperplane ideal is NOT the
leading hyperplane ideal: `X_0` belongs to the leading one (a generator)
but not to the tail one. -/
theorem tailIdeal_ne_subspaceOne (n : ℕ) (hn : 1 ≤ n) :
    tailIdeal n ≠ subspaceIdeal n 1 hn := by
  intro h
  have hmem : (X ⟨0, by omega⟩ : subspaceRing n) ∈ tailIdeal n := by
    rw [h]
    exact mem_subspaceIdeal_of_var hn (by simp)
  exact X_zero_not_mem_tailIdeal n hn hmem

/-- **L3 — THE POINT-MOVING RECEIPT.**  The coordinate swap does NOT fix
the honest codimension-1 subspace point: the point's image carries the
tail hyperplane ideal, the point itself the leading one, and the two ideals
are distinct — so the image point is distinct from the point (the
`congrArg`-transport route on the ideal receipt, the twin of
`GSTQuadricRulingPointSwap.lean:177-183`'s `projectiveSpectrum_ext`
consumption, stated here through the ideal inequality). -/
theorem ambientSwap_moves_subspacePoint (n : ℕ) (hn : 1 ≤ n) :
    (ambientCoordinateSwap n).hom (subspacePoint n 1 hn) ≠ subspacePoint n 1 hn := by
  intro hpt
  have hIdeal := congrArg
    (fun z : projectiveSpace n => z.asHomogeneousIdeal.toIdeal) hpt
  rw [ambientSwap_subspacePoint_ideal n hn,
    subspacePoint_asHomogeneousIdeal_toIdeal n 1 hn] at hIdeal
  exact tailIdeal_ne_subspaceOne n hn hIdeal

/-- **THE COORDINATE SWAP IS NOT THE IDENTITY** — the first non-identity
endomorphism receipt of the corpus: the swap moves the honest
codimension-1 subspace point, and the identity fixes every point. -/
theorem ambientCoordinateSwap_ne_id (n : ℕ) (hn : 1 ≤ n) :
    (ambientCoordinateSwap n).hom ≠ 𝟙 (projectiveWorld n).X := by
  intro h
  refine ambientSwap_moves_subspacePoint n hn ?_
  rw [h]
  rfl

/-! ## §6 The concrete graph-letter row (the non-scalar letter front) -/

section Letter

variable (inp : ClassicalG0Inputs)

/-- **THE CONCRETE NON-DIAGONAL LETTER** — the coordinate swap's graph
letter: a genuine realized closed correspondence of the canonical genuine
family at the ambient world, at every weight, from the green G0-D adapter
(`canonicalGraphLetter`); the swap is a genuine complex-scheme endomorphism
by §4 and is not the identity by §5. -/
noncomputable def ambientSwapLetter (n : ℕ) (p : ℕ) :
    RealizedFiniteClosedCorrespondence (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) p :=
  canonicalGraphLetter inp (projectiveWorld n) (ambientCoordinateSwap n) p

/-- **THE CONCRETE LETTER IS HODGE-COMPATIBLE AT THE AMBIENT CHART** —
under the wave-9 pure-(p,p) bigrading premise (the carrier-generic
spelling), the lane-14-a free-compat row greens the coordinate swap's
graph letter: the first CONCRETE non-diagonal Hodge-compatible letter
family of the corpus, feeding the rank-≥ 2 supply front of the wave-13
diagonal classification.  The fold-spanning and the non-scalarity of the
letter remain the open supply frontier and are NOT claimed here. -/
theorem ambientSwapLetter_hodgeCompatible (n : ℕ) (p : ℕ)
    (hbg : inp.hodgeBigrading (projectiveWorld n) p = purePPBigrading _ p) :
    (ambientSwapLetter inp n p).HodgeCompatible :=
  canonical_ambient_graphLetter_hodgeCompatible hbg (ambientCoordinateSwap n)

end Letter

/-! ## Receipts (zero placeholder tokens, zero kernel-bridging tactics) -/

#check ambientSwapEquiv
#check ambientSwapEquiv_symm
#check ambientRingSwap_X_val
#check ambientRingSwap_sq
#check ambientRingSwap_mem_homogeneousSubmodule
#check ambientSwapGraded
#check ambientSwapGraded_X
#check ambientSwapGraded_sq
#check ambientSwapGraded_surjective
#check ambientSwap_irrelevant_le
#check ambientSwapGraded_gradedZero_algebraMap
#check ambientSwap_over_base
#check ambientSwap_hom_sq
#check ambientCoordinateSwap
#check ambientCoordinateSwap_sq
#check ambientCoordinateSwap_isIso
#check ambientCoordinateSwap_apply_ideal
#check tailIdeal
#check subspaceOne_comap_swap
#check ambientSwap_subspacePoint_ideal
#check X_zero_not_mem_tailIdeal
#check tailIdeal_ne_subspaceOne
#check ambientSwap_moves_subspacePoint
#check ambientCoordinateSwap_ne_id
#check ambientSwapLetter
#check ambientSwapLetter_hodgeCompatible

#print axioms ambientSwapEquiv_symm
#print axioms ambientRingSwap_X_val
#print axioms ambientRingSwap_sq
#print axioms ambientRingSwap_mem_homogeneousSubmodule
#print axioms ambientSwapGraded_X
#print axioms ambientSwapGraded_sq
#print axioms ambientSwapGraded_surjective
#print axioms ambientSwap_irrelevant_le
#print axioms ambientSwapGraded_gradedZero_algebraMap
#print axioms ambientSwap_over_base
#print axioms ambientSwap_hom_sq
#print axioms ambientCoordinateSwap
#print axioms ambientCoordinateSwap_sq
#print axioms ambientCoordinateSwap_isIso
#print axioms ambientCoordinateSwap_apply_ideal
#print axioms subspaceOne_comap_swap
#print axioms ambientSwap_subspacePoint_ideal
#print axioms X_zero_not_mem_tailIdeal
#print axioms tailIdeal_ne_subspaceOne
#print axioms ambientSwap_moves_subspacePoint
#print axioms ambientCoordinateSwap_ne_id
#print axioms ambientSwapLetter
#print axioms ambientSwapLetter_hodgeCompatible

end GSTAmbientCoordinateSwap

end -- noncomputable section

/-!
MODULE STATUS (Wave 14, lane 14-c — the ambient coordinate-swap
endomorphism).  New content: the index reversal `a ↦ n - a` (§1), its
`renameEquiv` on the ambient homogeneous coordinate ring with the `X`-rule,
the involution law and the degree-preservation receipt (§2), the flat
graded homomorphism with the graded square law, surjectivity, the
irrelevant-ideal hypothesis and the constants triangle (§3), the scheme
endomorphism of the ambient projective world over `Spec ℂ`, squaring to the
identity, hence an isomorphism (§4), THE POINT-MOVING AND NON-IDENTITY
RECEIPTS (§5: the `rfl` point-action receipt, the leading-to-tail
hyperplane ideal exchange, the `X_0 ∉ span{X_n}` evaluation receipt, the
moved honest codimension-1 subspace point, and the first non-identity
endomorphism receipt of the corpus), and THE CONCRETE GRAPH-LETTER ROW
(§6: the coordinate swap's graph letter of the canonical genuine family,
Hodge-compatible at the ambient chart under the wave-9 bigrading premise —
the concrete non-diagonal letter feeding the rank-≥ 2 supply front; the
fold-spanning and non-scalarity remain the open frontier and are NOT
claimed).  ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new
axioms; expected axiom set for every `#print axioms` receipt above:
`[propext, Classical.choice, Quot.sound]`.

REPAIR-ROUND SCARS anticipated (the twin-lane receipts): the coe law on
`Ideal.mem_comap` outputs (the `refine` `.mpr` + show-bridge discipline of
`GSTQuadricRulingPointSwap.lean`, repair 1); the Fin-index transports by
`congrArg` (never a rewrite on the Fin index — the wave-14-b era-scar);
the `rfl` point-action receipt (the `ProjectiveSpectrum.comapFun` chain —
green at both twin lanes); the identity-application epilogue of
`ambientCoordinateSwap_ne_id` (fallbacks: the `Scheme.Hom` coe-id lemma of
the pinned Mathlib generation, or a `congrArg`-transport through the
continuous-map level).

REGISTRATION NOTE for the push protocol (WAVE2 §P): register as a NEW ROOT
of `GSTHodgeProofSpineLib` (append `"GSTAmbientCoordinateSwap"` after
`"GSTAmbientSubspaceSource"` in the roots list at lakefile.toml:2154-2155)
and regenerate the module inventory (scripts/gst-proof/import-map.py) in
the SAME commit.  The import cone here is Mathlib plus the wave-14 cone
(GSTAmbientSubspaceSource) and the general over-base machinery
(GSTFiniteLineOverBase, 10 modules, no quarantined content, no
`GSTTwelvePoint*`, no `GSTUniversalClosure`, no
`GSTDegenerateFamilyRefutation` — verified mechanically pre-push); no new
module enters any checked lane's closure.  Named next strikes: the reduced
one-weight trace route for `hne` at the subspace cycle
(`cycleClass_ne_zero_of_effective_presentation`), the Betti `hrank` rows,
the Weil-fixture tolerance supply, C-1 finiteness, and the fold-spanning
face of the non-scalar letter front opened here.
-/
