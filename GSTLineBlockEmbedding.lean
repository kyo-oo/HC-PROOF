import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GSTFiniteLineRing
import GSTProjectiveOverC
import GSTFiniteLineWorldCarrier
import GSTNativeCodimensionCyclePresentation
import GSTFiniteLinePointAlgebra

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# STRIKE S1-A1 — GAP-A: THE BLOCK EMBEDDING (the keystone of route (a))

The block embedding `e_c : ℙ¹ ⟶ (finiteLineWorld M).X` — the c-th
coordinate line as a closed subscheme of the finite-line world — and its
closed-immersion certification.  This is GAP-A of the block-pair supply
design (`GSTFiniteLineShiftSupply.lean:499-522`): the geometry keystone
of route (a), the ECS-obstructed successor-fold supply's sole new
geometry.

* §1 the homogeneous-aeval bridge: a family of degree-one polynomials
  preserves total-degree homogeneity under `aeval` (both the retraction
  family `blockVarFamily` and the section family `blockInclFamily` take
  values in degree-one elements);
* §2 the graded section σ = `blockSection` (quotient ∘ blockInclAt),
  its graded law and the section law `f ∘ σ = id`;
* §3 the graded retraction `blockProjGradedHom` (the `→+*ᵍ` flat
  structure on the descended block projection), the kernel law (the
  kernel IS the c-th generic ideal), and the surjectivity;
* §4 the irrelevant-ideal hypothesis for `Proj.map` via the section
  lift (the cleaner twin of the carrier's `line_irrelevant_le`);
* §5 the embedding definition (`Proj.map` of the graded retraction);
* §6 the cover twins at the world grading (the D+(s_a) charts of the
  world cover it);
* §7 the Away-lift surjectivity — UNIFORM over all `a : Fin (2M)`
  (the σ-lift replaces the ambient cascade's rename roundtrip; the
  outside-block charts' target element is `0`, homogeneous of degree
  one, and the lift is unchanged);
* §8 the per-chart cascade — the five-stage transposition of the
  certified `GSTFiniteLineClosedImmersion.chart_closed`, uniform over
  all charts (the degenerate outside charts run the same cascade at
  `D+(0) = ∅` and the zero ring);
* §9 the assembly: `lineBlockEmbedding_closedImmersion` via
  `IsZariskiLocalAtTarget.of_iSup_eq_top`;
* §10 the image law: the image of `e_c` at coheight-one points is
  exactly the c-th line (the comap form), via the kernel law and the
  surjective prime correspondence with the projector-stability lemma.

Every Mathlib name is pin-verified at 51e6992efd06126df61a496bebf8f49482a4e129
(reference copies under research/pin/mathlib-51e6992/) or CI-green in
the corpus.  Zero sorry, zero new axioms.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry CategoryTheory
open GSTProjectiveOverC GSTFiniteLineRing GSTFiniteLineWorldCarrier
  GSTFiniteLinePointAlgebra GSTNativeCodimensionCyclePresentation
open MvPolynomial DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GSTLineBlockEmbedding

/-! ## §1 The homogeneous-aeval bridge -/

/-- **THE FAMILY BRIDGE, PRIME-HOMOGENEITY** — every value of the block
retraction family (`Y`, `Z`, or `0`) is homogeneous of degree one
(`0` is homogeneous of every degree). -/
theorem blockVarFamily_isHomogeneous_one (M : ℕ) (c : Fin M) (a : Fin (2 * M)) :
    IsHomogeneous (blockVarFamily M c a) 1 := by
  unfold blockVarFamily
  by_cases h1 : a.val = 2 * c.val
  · rw [if_pos h1]; exact isHomogeneous_X _ _
  · by_cases h2 : a.val = 2 * c.val + 1
    · rw [if_neg h1, if_pos h2]; exact isHomogeneous_X _ _
    · rw [if_neg h1, if_neg h2]; exact isHomogeneous_zero _ _ (1 : ℕ)  -- R9-R09: the vintage signature is (σ) (R) [inst] (n) — pin MvPolynomial_Homogeneous.lean:166 (variable (σ) l.137, variable (R) l.164)

/-- **THE FAMILY BRIDGE, SECTION-HOMOGENEITY** — every value of the
block substitution family is a variable, homogeneous of degree one. -/
theorem blockInclFamily_isHomogeneous_one (M : ℕ) (c : Fin M) (a : Fin 2) :
    IsHomogeneous (blockInclFamily M c a) 1 :=
  isHomogeneous_X _ _

/-- **THE MONOMIAL-IMAGE FORMULA** — under `aeval` of a family, a
monomial maps to the constant times the product of the family powers
(`MvPolynomial.monomial_eq` + the `Finsupp.prod` unfold — the pin's own
`simp only [Finsupp.prod]` idiom at Algebra_MvPolynomial_Basic.lean:309). -/
theorem aeval_monomial_eq {σ₁ σ₂ : Type*}
    [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₂] [DecidableEq σ₂]
    (φ : σ₁ → MvPolynomial σ₂ ℂ) (e : σ₁ →₀ ℕ) (r : ℂ) :
    MvPolynomial.aeval φ (MvPolynomial.monomial e r) =
      MvPolynomial.C r * ∏ k ∈ e.support, (φ k) ^ e k := by
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C]
  simp only [Finsupp.prod, map_prod, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.algebraMap_eq]

/-- **THE HOMOGENEOUS-AEVAL BRIDGE** — a family of degree-one
polynomials preserves total-degree homogeneity under `aeval`: the image
of a degree-`n` homogeneous polynomial is degree-`n` homogeneous.
Route (the corpus's own support-decomposition idiom,
`GSTFiniteLinePointAlgebra.lean:829-836`): `as_sum` decomposes into
monomials; per monomial, the weight law `ht hne : Finsupp.weight 1 e = n`
(corpus :836) and the monomial-image formula give `C r * ∏ (φ k)^(e k)`;
the product is homogeneous of degree `∑ (1 * e k) = n`
(`IsHomogeneous.prod` + `IsHomogeneous.pow` from the degree-one family
law); `IsHomogeneous.C_mul` and `IsHomogeneous.sum` close. -/
theorem aeval_isHomogeneous_of_one {σ₁ σ₂ : Type*}
    [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₂] [DecidableEq σ₂]
    (φ : σ₁ → MvPolynomial σ₂ ℂ) (hφ : ∀ k, IsHomogeneous (φ k) 1)
    {n : ℕ} {t : MvPolynomial σ₁ ℂ} (ht : IsHomogeneous t n) :
    IsHomogeneous (MvPolynomial.aeval φ t) n := by
  rw [MvPolynomial.as_sum t, map_sum]
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  -- the monomial is live: its coefficient is nonzero, so its weight is n
  have hne : MvPolynomial.coeff e t ≠ 0 :=
    (MvPolynomial.mem_support_iff).mp he
  have hwen : Finsupp.weight 1 e = n := ht hne
  -- the image of the monomial
  rw [aeval_monomial_eq φ e (MvPolynomial.coeff e t)]
  -- the support-sum bookkeeping: Finsupp.weight is the support sum
  have hsum : (∑ k ∈ e.support, 1 * e k) = n := by
    have h1 : Finsupp.weight 1 e = ∑ k ∈ e.support, 1 * e k := by
      -- R9-R09: the vintage weight is the `(linearCombination ℕ w).toAddMonoidHom`
      -- composition; the pin's own unfold chain kills it in one pass
      -- (MvPolynomial_Homogeneous.lean:65-67).  R9-R11b (the two-CI-hang
      -- kill): adding `Finsupp.sum`'s equation lemma to the weight/lsum
      -- unfold chain PING-PONGS (run 50815404527 AND run 50826377469 both
      -- froze silently at exactly this site — the module never printed a
      -- single line).  The residue the certified chain leaves is the
      -- 2-arg `e.sum fun i c => c` against the `1 * e k` RHS; it closes
      -- by the DEFINITIONAL show (Finsupp.sum IS the support sum,
      -- delta+beta) + a one_mul Finset-congruence term — zero simp.
      simp only [Finsupp.weight, LinearMap.toAddMonoidHom_coe, Finsupp.linearCombination,
        Pi.one_apply, Finsupp.coe_lsum, LinearMap.coe_smulRight, LinearMap.id_coe, id,
        smul_eq_mul, mul_one]
      show ∑ i ∈ e.support, e i = ∑ k ∈ e.support, 1 * e k
      exact Finset.sum_congr rfl fun k _ => (one_mul (e k)).symm
    rw [← h1]; exact hwen
  -- the product of the degree-`e k` factors is homogeneous of degree n
  have hprod : IsHomogeneous (∏ k ∈ e.support, (φ k) ^ e k) n := by
    have h := IsHomogeneous.prod (e.support) (fun k => (φ k) ^ e k)
      (fun k => 1 * e k) (fun k _hk => IsHomogeneous.pow (hφ k) (e k))
    rw [hsum] at h
    exact h
  exact IsHomogeneous.C_mul hprod _

/-! ## §2 The graded section -/

/-- **THE GRADED SECTION** — the substitution into the c-th block,
descended to the quotient: the σ of the design. -/
def blockSection (M : ℕ) (c : Fin M) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] lineQuotient M :=
  (lineQuotientMap M).comp (blockInclAt M c)

theorem blockSection_apply (M : ℕ) (c : Fin M) (b : MvPolynomial (Fin 2) ℂ) :
    blockSection M c b = lineQuotientMap M (blockInclAt M c b) := rfl

/-- **THE SECTION LAW** — retraction-after-section is the identity on
the ℙ¹ coordinate ring (the corpus's own `blockProjAt_comp_blockInclAt`
descended one layer up). -/
theorem blockProjQuotAt_comp_blockSection (M : ℕ) (c : Fin M) :
    (blockProjQuotAt M c).comp (blockSection M c) =
      AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
  refine MvPolynomial.algHom_ext fun a => ?_
  show blockProjQuotAt M c (blockSection M c (X a)) = X a
  rw [blockSection_apply, blockProjQuotAt_mk]
  have hfun := DFunLike.congr_fun (blockProjAt_comp_blockInclAt M c) (X a)
  exact hfun

theorem blockSection_apply_eq (M : ℕ) (c : Fin M) (b : MvPolynomial (Fin 2) ℂ) :
    blockProjQuotAt M c (blockSection M c b) = b := by
  have h := blockProjQuotAt_comp_blockSection M c
  exact DFunLike.congr_fun h b

/-- **THE SECTION'S GRADED LAW** — σ carries degree-n pieces of the ℙ¹
grading into the degree-n pieces of the world grading. -/
theorem blockSection_mem (M : ℕ) (c : Fin M) {n : ℕ}
    {b : MvPolynomial (Fin 2) ℂ} (hb : b ∈ ProjectiveGrading 1 n) :
    blockSection M c b ∈ lineGrading M n := by
  have hb' : IsHomogeneous b n := (mem_homogeneousSubmodule _ _).mp hb
  have h1 : IsHomogeneous (blockInclAt M c b) n :=
    aeval_isHomogeneous_of_one (blockInclFamily M c)
      (blockInclFamily_isHomogeneous_one M c) hb'
  exact lineQuotientMap_mem_lineGrading M n _
    ((mem_homogeneousSubmodule _ _).mpr h1)

/-- **THE RETRACTION'S GRADED LAW** — the descended block projection
carries degree-n pieces into degree-n pieces. -/
theorem blockProjQuotAt_mem (M : ℕ) (c : Fin M) {n : ℕ} {y : lineQuotient M}
    (hy : y ∈ lineGrading M n) :
    blockProjQuotAt M c y ∈ ProjectiveGrading 1 n := by
  obtain ⟨t, ht, rfl⟩ := (mem_lineGrading M n y).mp hy
  have ht' : IsHomogeneous t n := (mem_homogeneousSubmodule _ _).mp ht
  have h1 : IsHomogeneous (blockProjAt M c t) n :=
    aeval_isHomogeneous_of_one (blockVarFamily M c)
      (blockVarFamily_isHomogeneous_one M c) ht'
  exact (mem_homogeneousSubmodule _ _).mpr h1

/-! ## §3 The graded retraction, the kernel law, the surjectivity -/

/-- **THE GRADED RETRACTION** — the `→+*ᵍ` flat structure on the
descended block projection, feeding `Proj.map` (the twin of the
carrier's `lineGradedQuotientHom` at
GSTFiniteLineWorldCarrier.lean:596). -/
noncomputable def blockProjGradedHom (M : ℕ) (c : Fin M) :
    lineGrading M →+*ᵍ ProjectiveGrading 1 where
  toRingHom := (blockProjQuotAt M c).toRingHom
  map_mem := fun {_ y} hy => blockProjQuotAt_mem M c hy

/-- **THE KERNEL LAW AT THE BLOCK** — the kernel of the descended
retraction is exactly the c-th generic ideal (the audit's
`mem_lineGenericIdeal_iff` in ker form). -/
theorem ker_blockProjQuotAt (M : ℕ) (c : Fin M) :
    RingHom.ker (blockProjQuotAt M c).toRingHom = lineGenericIdeal M c := by
  apply le_antisymm
  · intro y hy
    rw [RingHom.mem_ker] at hy
    exact (mem_lineGenericIdeal_iff M c y).mpr hy
  · intro y hy
    rw [RingHom.mem_ker]
    exact (mem_lineGenericIdeal_iff M c y).mp hy

/-- **THE RETRACTION IS SURJECTIVE** — through the section. -/
theorem blockProjQuotAt_surjective (M : ℕ) (c : Fin M) :
    Function.Surjective (blockProjQuotAt M c) := by
  intro b
  exact ⟨blockSection M c b, blockSection_apply_eq M c b⟩

/-! ## §4 The irrelevant-ideal hypothesis -/

/-- **THE IRRELEVANCE LIFT** — the ℙ¹ irrelevant ideal lies in the
image of the world's: every positive-degree ℙ¹ element lifts along the
graded section to a positive-degree world element.  The cleaner twin
of the carrier's `line_irrelevant_le`: the section IS the lift. -/
theorem block_irrelevant_le (M : ℕ) (c : Fin M) :
    HomogeneousIdeal.irrelevant (ProjectiveGrading 1) ≤
      HomogeneousIdeal.map (blockProjGradedHom M c)
        (HomogeneousIdeal.irrelevant (lineGrading M)) := by
  show (HomogeneousIdeal.irrelevant (ProjectiveGrading 1)).toIdeal ≤
    (HomogeneousIdeal.map (blockProjGradedHom M c)
      (HomogeneousIdeal.irrelevant (lineGrading M))).toIdeal
  rw [HomogeneousIdeal.toIdeal_map, HomogeneousIdeal.toIdeal_irrelevant_le]
  intro i hi
  rw [SetLike.le_def]
  intro y hy
  have hsec : (blockProjGradedHom M c).toRingHom (blockSection M c y) = y := by
    show blockProjQuotAt M c (blockSection M c y) = y
    exact blockSection_apply_eq M c y
  rw [← hsec]
  refine Ideal.mem_map_of_mem _ ?_
  refine HomogeneousIdeal.mem_irrelevant_of_mem (lineGrading M) hi ?_
  exact blockSection_mem M c ((mem_homogeneousSubmodule _ _).mp hy)

/-! ## §5 The embedding -/

/-- **THE BLOCK EMBEDDING** — `ℙ¹ ⟶ finiteLineScheme M`, the `Proj.map`
of the graded retraction (the c-th coordinate line). -/
noncomputable def lineBlockEmbedding (M : ℕ) (c : Fin M) :
    (Proj (ProjectiveGrading 1)) ⟶ (finiteLineScheme M) :=
  Proj.map (blockProjGradedHom M c) (block_irrelevant_le M c)

/-! ## §6 The cover twins at the world grading -/

/-- **THE COVER TWIN (HOMOGENEITY)** — every world variable image is
homogeneous of degree one in the world grading. -/
theorem lineQuotCoverHomogeneous (M : ℕ) (a : Fin (2 * M)) :
    ∃ n : ℕ, lineQuotientMap M (X a) ∈ lineGrading M n :=
  ⟨1, lineQuotientMap_mem_lineGrading M 1 _
    ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X ℂ a))⟩

/-- **THE COVER TWIN (SPAN)** — the world variable images generate the
world ring over its degree-zero piece (the carrier's `lineCoverSpan`
transposed to the quotient grading). -/
theorem lineQuotCoverSpan (M : ℕ) :
    Algebra.adjoin ↥(lineGrading M 0)
      (Set.range fun a : Fin (2 * M) => lineQuotientMap M (X a)) = ⊤ := by
  set S := Algebra.adjoin ↥(lineGrading M 0)
      (Set.range fun a : Fin (2 * M) => lineQuotientMap M (X a))
  refine top_unique fun y hy => ?_
  clear hy
  obtain ⟨t, rfl⟩ := lineQuotientMap_surjective M y
  induction t using MvPolynomial.induction_on with
  | C a =>
      exact S.algebraMap_mem
        ⟨lineQuotientMap M (MvPolynomial.C a),
          lineQuotientMap_mem_lineGrading M 0 _
            ((mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_C (σ := Fin (2 * M)) (R := ℂ) a))⟩
  | add p q hp hq => exact S.add_mem hp hq
  | mul_X p a hp =>
      have hmul : lineQuotientMap M (p * X a) =
          lineQuotientMap M p * lineQuotientMap M (X a) := by
        rw [map_mul]
      rw [hmul]
      exact S.mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self a))

/-- **THE APPLIED COVER LEMMA** — the D+(s_a) charts cover the world. -/
theorem lineQuotCover_iSup (M : ℕ) :
    ⨆ a : Fin (2 * M),
      Proj.basicOpen (lineGrading M) (lineQuotientMap M (X a)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (lineGrading M)
    (fun a : Fin (2 * M) => lineQuotientMap M (X a))
    (lineQuotCoverHomogeneous M) (lineQuotCoverSpan M)

/-- The degree-one membership twin (the named extract, for §7/§8). -/
theorem lineQuot_mem_one (M : ℕ) (a : Fin (2 * M)) :
    lineQuotientMap M (X a) ∈ lineGrading M 1 :=
  lineQuotientMap_mem_lineGrading M 1 _
    ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X ℂ a))

/-! ## §7 The Away-lift surjectivity (uniform over all charts) -/

/-- **THE AWAY-LIFT SURJECTIVITY** — on EVERY chart `D+(s_a)` of the
world, the block chart ring map is surjective: every element of the
ℙ¹-side chart ring is a fraction `b / (f s_a)^n` (`Away.mk_surjective`);
the numerator lifts through the graded section (homogeneous of the same
degree); the section law closes the fraction equality.  UNIFORM over
all `a`: for the outside-block charts the target chart element is
`f s_a = 0` — the lift is unchanged, since `0` is homogeneous of every
degree and the section law still applies. -/
theorem blockAwayMap_surjective (M : ℕ) (c : Fin M) (a : Fin (2 * M)) :
    Function.Surjective
      (HomogeneousLocalization.Away.map (blockProjGradedHom M c)
        (lineQuotientMap M (X a))) := by
  intro z
  have hs : lineQuotientMap M (X a) ∈ lineGrading M 1 :=
    lineQuot_mem_one M a
  have hImg : (blockProjGradedHom M c) (lineQuotientMap M (X a)) ∈
      ProjectiveGrading 1 1 := (blockProjGradedHom M c).map_mem hs
  obtain ⟨n, b, hb, rfl⟩ :=
    HomogeneousLocalization.Away.mk_surjective (ProjectiveGrading 1) hImg z
  have ht : blockSection M c b ∈ lineGrading M (n • 1) :=
    blockSection_mem M c hb
  refine ⟨HomogeneousLocalization.Away.mk (lineGrading M)
    hs n (blockSection M c b) ht, ?_⟩  -- R9-R09: the mk hx slot IS `x ∈ 𝒜 (n • d)` at d := 1 (pin HomogeneousLocalization.lean:609) — ht lands bare
  first
  | rw [HomogeneousLocalization.Away.map_mk]
  | simp only [HomogeneousLocalization.Away.map_mk]
  have hsec : (blockProjGradedHom M c) (blockSection M c b) = b :=
    blockSection_apply_eq M c b
  -- R9-R11a (run 323 :336 kill): `rewrite [hsec]` on the `map_mk`-produced
  -- goal abstracts the NUMERATOR slot of `Away.mk`, whose membership-proof
  -- argument's TYPE still names the un-rewritten value — the motive
  -- `fun _a => mk … _a (map_mem … ht)` is ill-typed (the error body's own
  -- application-type-mismatch display).  The corpus's own fallback route
  -- closes without ever abstracting under the dependent proof: `val` is
  -- injective, `Away.val_mk` rewrites BOTH sides to plain fractions (whose
  -- statements do not mention the membership proofs at all), and only THEN
  -- does `hsec` rewrite the numerator — the two `val_mk`s first, `hsec`
  -- last, the residue closed by `rw`'s own `rfl` (proof irrelevance).
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk, hsec]

/-! ## §8 The per-chart cascade -/

/-- **THE PER-CHART CLOSED IMMERSION** — restricted to each basic open
chart `D+(s_a)` of the world, the block embedding is a closed
immersion: the chart factorization is `Spec` of the chart ring map
(the Away-lift, surjective by §7).  The five-stage transposition of the
certified `GSTFiniteLineClosedImmersion.chart_closed`, UNIFORM over all
charts (the outside-block charts run the same cascade at `D+(0) = ∅`
and the zero ring — `0` is homogeneous of degree one, so the
`basicOpenIsoSpec` and `awayι_comp_map` machinery applies verbatim). -/
theorem blockChart_closed (M : ℕ) (c : Fin M) (a : Fin (2 * M)) :
    IsClosedImmersion
      (lineBlockEmbedding M c ∣_
        Proj.basicOpen (lineGrading M) (lineQuotientMap M (X a))) := by
  have hsurj : Function.Surjective
      (HomogeneousLocalization.Away.map (blockProjGradedHom M c)
        (lineQuotientMap M (X a))) :=
    blockAwayMap_surjective M c a
  have hs : lineQuotientMap M (X a) ∈ lineGrading M 1 :=
    lineQuot_mem_one M a
  have hImg : (blockProjGradedHom M c) (lineQuotientMap M (X a)) ∈
      ProjectiveGrading 1 1 := (blockProjGradedHom M c).map_mem hs
  -- STAGE 0 (the retype): the embedding is its `Proj.map` body.
  rw [show (lineBlockEmbedding M c ∣_
      Proj.basicOpen (lineGrading M) (lineQuotientMap M (X a))) =
    (Proj.map (blockProjGradedHom M c) (block_irrelevant_le M c) ∣_
      (Proj.basicOpen (lineGrading M) (lineQuotientMap M (X a)))) from rfl]
  -- STAGE 2 (THE FACTORIZATION): the pin's own
  -- `fromOfGlobalSections_morphismRestrict` pattern, transposed.
  have hfac : (Proj.map (blockProjGradedHom M c) (block_irrelevant_le M c) ∣_
      (Proj.basicOpen (lineGrading M) (lineQuotientMap M (X a)))) =
      (Proj.basicOpenIsoSpec (ProjectiveGrading 1)
        ((blockProjGradedHom M c) (lineQuotientMap M (X a)))
        hImg zero_lt_one).hom ≫
        (Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.Away.map (blockProjGradedHom M c)
            (lineQuotientMap M (X a)))) ≫
          (Proj.basicOpenIsoSpec (lineGrading M)
            (lineQuotientMap M (X a)) hs zero_lt_one).inv) := by
    have h := Proj.awayι_comp_map (blockProjGradedHom M c)
      (block_irrelevant_le M c) zero_lt_one
      (lineQuotientMap M (X a)) hs
    rw [← Proj.basicOpenIsoSpec_inv_ι (ProjectiveGrading 1)
        ((blockProjGradedHom M c) (lineQuotientMap M (X a))) hImg zero_lt_one,
      ← Proj.basicOpenIsoSpec_inv_ι (lineGrading M)
        (lineQuotientMap M (X a)) hs zero_lt_one] at h
    simp only [CategoryTheory.Category.assoc] at h
    refine (CategoryTheory.Iso.inv_comp_eq
      (Proj.basicOpenIsoSpec (ProjectiveGrading 1)
        ((blockProjGradedHom M c) (lineQuotientMap M (X a)))
        hImg zero_lt_one)).mp ?_
    refine (CategoryTheory.cancel_mono
      (Proj.basicOpen (lineGrading M) (lineQuotientMap M (X a))).ι).mp ?_
    have e1 : ((Proj.basicOpenIsoSpec (ProjectiveGrading 1)
        ((blockProjGradedHom M c) (lineQuotientMap M (X a)))
        hImg zero_lt_one).inv ≫
      (Proj.map (blockProjGradedHom M c) (block_irrelevant_le M c) ∣_
        (Proj.basicOpen (lineGrading M) (lineQuotientMap M (X a))))) ≫
      (Proj.basicOpen (lineGrading M) (lineQuotientMap M (X a))).ι =
      (Proj.basicOpenIsoSpec (ProjectiveGrading 1)
        ((blockProjGradedHom M c) (lineQuotientMap M (X a)))
        hImg zero_lt_one).inv ≫
      ((Proj.map (blockProjGradedHom M c) (block_irrelevant_le M c) ∣_
        (Proj.basicOpen (lineGrading M) (lineQuotientMap M (X a)))) ≫
      (Proj.basicOpen (lineGrading M) (lineQuotientMap M (X a))).ι) :=
      CategoryTheory.Category.assoc _ _ _
    have e2 : (Proj.basicOpenIsoSpec (ProjectiveGrading 1)
        ((blockProjGradedHom M c) (lineQuotientMap M (X a)))
        hImg zero_lt_one).inv ≫
      ((Proj.map (blockProjGradedHom M c) (block_irrelevant_le M c) ∣_
        (Proj.basicOpen (lineGrading M) (lineQuotientMap M (X a)))) ≫
        (Proj.basicOpen (lineGrading M) (lineQuotientMap M (X a))).ι) =
      (Proj.basicOpenIsoSpec (ProjectiveGrading 1)
        ((blockProjGradedHom M c) (lineQuotientMap M (X a)))
        hImg zero_lt_one).inv ≫
      ((Proj.map (blockProjGradedHom M c) (block_irrelevant_le M c) ⁻¹ᵁ
        (Proj.basicOpen (lineGrading M) (lineQuotientMap M (X a)))).ι ≫
      Proj.map (blockProjGradedHom M c) (block_irrelevant_le M c)) :=
      congrArg (fun t => (Proj.basicOpenIsoSpec (ProjectiveGrading 1)
          ((blockProjGradedHom M c) (lineQuotientMap M (X a)))
          hImg zero_lt_one).inv ≫ t)
        (AlgebraicGeometry.morphismRestrict_ι
          (Proj.map (blockProjGradedHom M c) (block_irrelevant_le M c))
          (Proj.basicOpen (lineGrading M) (lineQuotientMap M (X a))))
    have e4 : Spec.map (CommRingCat.ofHom
        (HomogeneousLocalization.Away.map (blockProjGradedHom M c)
          (lineQuotientMap M (X a)))) ≫
        ((Proj.basicOpenIsoSpec (lineGrading M)
          (lineQuotientMap M (X a)) hs zero_lt_one).inv ≫
        (Proj.basicOpen (lineGrading M) (lineQuotientMap M (X a))).ι) =
        (Spec.map (CommRingCat.ofHom
          (HomogeneousLocalization.Away.map (blockProjGradedHom M c)
            (lineQuotientMap M (X a)))) ≫
          (Proj.basicOpenIsoSpec (lineGrading M)
            (lineQuotientMap M (X a)) hs zero_lt_one).inv) ≫
        (Proj.basicOpen (lineGrading M) (lineQuotientMap M (X a))).ι :=
      (CategoryTheory.Category.assoc _ _ _).symm
    exact e1.trans (e2.trans (h.trans e4))
  rw [hfac]
  -- STAGE 3-5 (the peels + the affine closer)
  simp only [← CategoryTheory.Category.assoc]
  refine (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _
    (Proj.basicOpenIsoSpec (lineGrading M)
      (lineQuotientMap M (X a)) hs zero_lt_one).inv).mpr ?_
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    (Proj.basicOpenIsoSpec (ProjectiveGrading 1)
      ((blockProjGradedHom M c) (lineQuotientMap M (X a)))
      hImg zero_lt_one).hom _).mpr ?_
  exact IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom
      (HomogeneousLocalization.Away.map (blockProjGradedHom M c)
        (lineQuotientMap M (X a)))) hsurj

/-! ## §9 THE ASSEMBLY -/

/-- **THE BLOCK EMBEDDING IS A CLOSED IMMERSION** — GAP-A DISCHARGED:
the c-th coordinate line embeds as a closed subscheme of the
finite-line world, chartwise on the world's D+(s_a) cover (§6), each
restriction closed by §8, assembled by
`IsZariskiLocalAtTarget.of_iSup_eq_top`. -/
theorem lineBlockEmbedding_closedImmersion (M : ℕ) (c : Fin M) :
    IsClosedImmersion (lineBlockEmbedding M c) :=
  IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
    (fun a : Fin (2 * M) =>
      Proj.basicOpen (lineGrading M) (lineQuotientMap M (X a)))
    (lineQuotCover_iSup M)
    (fun a => blockChart_closed M c a)

/-! ## §10 The image law -/

/-- **THE PROJECTOR-STABILITY LEMMA** — for any world element, the
difference to its block-c projection lies in the c-th generic ideal
(the retraction kills the difference). -/
theorem sub_projector_mem_lineGenericIdeal (M : ℕ) (c : Fin M)
    (y : lineQuotient M) :
    y - blockSection M c (blockProjQuotAt M c y) ∈ lineGenericIdeal M c := by
  rw [← ker_blockProjQuotAt M c, RingHom.mem_ker]
  show blockProjQuotAt M c
      (y - blockSection M c (blockProjQuotAt M c y)) = 0
  rw [map_sub, blockSection_apply_eq, sub_self]

/-- **THE KERNEL LIES UNDER EVERY COMAP** — the c-th generic ideal (the
kernel) lies under the comap of any ℙ¹ ideal. -/
theorem lineGenericIdeal_le_comap (M : ℕ) (c : Fin M)
    (J : Ideal (MvPolynomial (Fin 2) ℂ)) :
    lineGenericIdeal M c ≤
      Ideal.comap (blockProjQuotAt M c).toRingHom J := by
  intro y hy
  simp only [Ideal.mem_comap]
  have h0 : (blockProjQuotAt M c).toRingHom y = 0 :=
    (mem_lineGenericIdeal_iff M c y).mp hy
  rw [h0]
  exact J.zero_mem

/-- **THE IMAGE IDEAL IS PRIME** — the image of a prime world ideal
under the surjective block retraction is prime (the kernel lies in the
prime; the direct style of the corpus's `lineGenericIdeal_isPrime`,
lifted through the surjective correspondence). -/
theorem imageIdeal_isPrime (M : ℕ) (c : Fin M)
    (P : Ideal (lineQuotient M)) (hP : P.IsPrime)
    (hker : lineGenericIdeal M c ≤ P) :
    (Ideal.map (blockProjQuotAt M c).toRingHom P).IsPrime := by
  have hsurj : Function.Surjective (blockProjQuotAt M c) :=
    blockProjQuotAt_surjective M c
  have hone : (1 : MvPolynomial (Fin 2) ℂ) ∈
      Ideal.map (blockProjQuotAt M c).toRingHom P → False := by
    intro h1
    obtain ⟨p, hp, hfp⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp h1
    have hsub : p - 1 ∈ lineGenericIdeal M c := by
      rw [← ker_blockProjQuotAt M c, RingHom.mem_ker]
      show blockProjQuotAt M c (p - 1) = 0
      have hf1 : blockProjQuotAt M c (1 : lineQuotient M) = 1 := by
        have hsec1 : blockSection M c (1 : MvPolynomial (Fin 2) ℂ) =
            (1 : lineQuotient M) := by
          have : blockSection M c (1 : MvPolynomial (Fin 2) ℂ) =
              lineQuotientMap M (blockInclAt M c
                (1 : MvPolynomial (Fin 2) ℂ)) := rfl
          rw [this, map_one, map_one]
        rw [← hsec1]
        exact blockSection_apply_eq M c 1
      have hfp' : blockProjQuotAt M c p = 1 := hfp
      rw [map_sub, hfp', hf1, sub_self]
    have hmem : (1 : lineQuotient M) ∈ P := by
      have h1' : p - 1 ∈ P := hker hsub
      have hE : (1 : lineQuotient M) = p - (p - 1) := by ring
      rw [hE]
      exact P.sub_mem hp h1'
    exact hP.ne_top' (P.eq_top_iff_one.mpr hmem)
  refine ⟨?_, ?_⟩
  · intro htop
    exact hone (by rw [htop]; trivial)
  · intro x y hxy
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    have hxy' : blockProjQuotAt M c (a * b) ∈
        Ideal.map (blockProjQuotAt M c).toRingHom P := by
      rw [map_mul]; exact hxy
    obtain ⟨p, hp, hfp⟩ :=
      (Ideal.mem_map_iff_of_surjective _ hsurj).mp hxy'
    have hsub : a * b - p ∈ lineGenericIdeal M c := by
      rw [← ker_blockProjQuotAt M c, RingHom.mem_ker]
      show blockProjQuotAt M c (a * b - p) = 0
      have hfp' : blockProjQuotAt M c p =
          blockProjQuotAt M c a * blockProjQuotAt M c b := by
        rw [hfp, map_mul]
      rw [map_sub, map_mul, hfp', sub_self]
    have hmem : a * b ∈ P := by
      have h2 : a * b - p ∈ P := hker hsub
      have hE : a * b = p + (a * b - p) := by ring
      rw [hE]
      exact P.add_mem hp h2
    rcases hP.mem_or_mem hmem with h | h
    · exact Or.inl (Ideal.mem_map_of_mem _ h)
    · exact Or.inr (Ideal.mem_map_of_mem _ h)

/-- **THE COMAP-MAP ROUNDTTRIP** — for a world ideal over the kernel,
pulling back its image under the surjection returns it. -/
theorem comap_map_eq_of_le_ker (M : ℕ) (c : Fin M)
    (P : Ideal (lineQuotient M))
    (hker : lineGenericIdeal M c ≤ P) :
    Ideal.comap (blockProjQuotAt M c).toRingHom
        (Ideal.map (blockProjQuotAt M c).toRingHom P) = P := by
  have hsurj : Function.Surjective (blockProjQuotAt M c) :=
    blockProjQuotAt_surjective M c
  apply le_antisymm
  · intro y hy
    obtain ⟨p, hp, hfp⟩ :=
      (Ideal.mem_map_iff_of_surjective _ hsurj).mp
      (show (blockProjQuotAt M c).toRingHom y ∈
        Ideal.map (blockProjQuotAt M c).toRingHom P by
        simpa only [Ideal.mem_comap] using hy)
    have hsub : y - p ∈ lineGenericIdeal M c := by
      rw [← ker_blockProjQuotAt M c, RingHom.mem_ker]
      show blockProjQuotAt M c (y - p) = 0
      have hfp' : blockProjQuotAt M c p = blockProjQuotAt M c y := hfp
      rw [map_sub, hfp', sub_self]
    have hE : y = p + (y - p) := by ring
    rw [hE]
    exact P.add_mem hp (hker hsub)
  · intro y hy
    simp only [Ideal.mem_comap]
    exact Ideal.mem_map_of_mem _ hy

/-- **THE PROJECTOR-STABILITY RECEIPT AT A VARIABLE** — if a ℙ¹ variable
lies in the image ideal, then its section image (the block variable's
world image) lies in the world ideal: the preimage `p` sits in the
prime, the projector `σ (f p)` differs from `p` by a kernel element
(the §10 stability lemma), so `σ (f p) ∈ P`; and `σ (f p) = σ (X a)` is
the block variable's image. -/
theorem section_var_mem {M : ℕ} {c : Fin M}
    {P : Ideal (lineQuotient M)}
    (hker : lineGenericIdeal M c ≤ P)
    (a : Fin 2) (hvar : (MvPolynomial.X a : MvPolynomial (Fin 2) ℂ) ∈
      Ideal.map (blockProjQuotAt M c).toRingHom P) :
    lineQuotientMap M (blockInclFamily M c a) ∈ P := by
  have hsurj : Function.Surjective (blockProjQuotAt M c) :=
    blockProjQuotAt_surjective M c
  obtain ⟨p, hp, hfp⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hvar
  have hproj : blockSection M c (blockProjQuotAt M c p) ∈ P := by
    have hsub : p - blockSection M c (blockProjQuotAt M c p) ∈
        lineGenericIdeal M c :=
      sub_projector_mem_lineGenericIdeal M c p
    have hE : blockSection M c (blockProjQuotAt M c p) =
        p - (p - blockSection M c (blockProjQuotAt M c p)) := by ring
    rw [hE]
    exact P.sub_mem hp (hker hsub)
  rw [hfp] at hproj
  have hsec : blockSection M c (MvPolynomial.X a) =
      lineQuotientMap M (blockInclFamily M c a) := by
    rw [blockSection_apply, blockInclAt_X]
  rw [hsec] at hproj
  exact hproj

/-- **THE ℙ¹ POINT OF A WORLD POINT ON THE LINE** — for a coheight-one
world point on the c-th line, the ℙ¹ point whose comap is the world
point's ideal: the image ideal (the homogeneous ideal map), prime by
the surjective correspondence, irrelevant-avoiding by the
projector-stability argument (both block-variable images land in the
world ideal, hence ALL variable images do, hence the world's
irrelevant ideal would lie in the world ideal — contradiction). -/
noncomputable def lineBlockEmbedding_pointOfOnLine (M : ℕ) (c : Fin M)
    (x : CodimensionPoint (finiteLineScheme M) 1)
    (hx : lineGenericIdeal M c ≤ x.1.asHomogeneousIdeal.toIdeal) :
    ProjectiveSpectrum (ProjectiveGrading 1) where
  asHomogeneousIdeal :=
    HomogeneousIdeal.map (blockProjGradedHom M c) x.1.asHomogeneousIdeal
  isPrime := by
    have h1 : (HomogeneousIdeal.map (blockProjGradedHom M c)
        x.1.asHomogeneousIdeal).toIdeal.IsPrime := by
      rw [HomogeneousIdeal.toIdeal_map]
      exact imageIdeal_isPrime M c _ x.1.isPrime hx
    exact h1
  not_irrelevant_le := by
    intro hle
    have hIT : (HomogeneousIdeal.irrelevant (ProjectiveGrading 1)).toIdeal ≤
        (HomogeneousIdeal.map (blockProjGradedHom M c)
          x.1.asHomogeneousIdeal).toIdeal :=
      (toIdeal_le_toIdeal_iff).mpr hle
    -- both ℙ¹ variables lie in the image ideal (positive-degree members)
    have hvar : ∀ a : Fin 2,
        (MvPolynomial.X a : MvPolynomial (Fin 2) ℂ) ∈
        (HomogeneousIdeal.map (blockProjGradedHom M c)
          x.1.asHomogeneousIdeal).toIdeal := by
      intro a
      exact hIT (HomogeneousIdeal.mem_irrelevant_of_mem
        (ProjectiveGrading 1) (by omega)
        ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X _ _)))
    -- so both block-variable world images lie in the world ideal
    have hmemvar : ∀ a : Fin 2,
        lineQuotientMap M (blockInclFamily M c a) ∈
          x.1.asHomogeneousIdeal.toIdeal := by
      intro a
      have h2 := hvar a
      rw [HomogeneousIdeal.toIdeal_map] at h2
      exact section_var_mem hx a h2
    -- all variable images lie in the world ideal
    have hall : ∀ a : Fin (2 * M), lineQuotientMap M (X a) ∈
        x.1.asHomogeneousIdeal.toIdeal := by
      intro a
      rcases eq_or_ne (a.val / 2) c.val with h | h
      · have h2 : a.val = 2 * c.val ∨ a.val = 2 * c.val + 1 := by omega
        rcases h2 with hL | hR
        · rw [show a = blockVarLeft M c from Fin.ext (by
              rw [blockVarLeft_val]; exact hL)]
          exact hmemvar ⟨0, by omega⟩
        · rw [show a = blockVarRight M c from Fin.ext (by
              rw [blockVarRight_val]; exact hR)]
          exact hmemvar ⟨1, by omega⟩
      · exact hx (mem_lineGenericIdeal M c h)
    exact x.1.not_irrelevant_le (irrelevant_le_of_mem_variables M _ hall)

/-- **GAP-A, THE IMAGE LAW** — the image of the block embedding at
coheight-one points is exactly the c-th line: a coheight-one world
point's ideal is the comap of a ℙ¹ point's ideal along the graded
retraction iff the point's component index is `c`.  (→) every comap
contains the kernel = the c-th generic ideal, so the point lies on
line c, and the unique generic above it is the c-th generic point
(the coheight mismatch `1 ≠ 0` upgrades the specialization `≤` to
`<`).  (←) the index law identifies the component's generic point
with the c-th; the above-ness gives the ideal containment; the
constructed ℙ¹ point's comap is the world ideal by the roundtrip. -/
theorem lineBlockEmbedding_image (M : ℕ) (c : Fin M)
    (x : CodimensionPoint (finiteLineScheme M) 1) :
    (∃ Q : ProjectiveSpectrum (ProjectiveGrading 1),
        Ideal.comap (blockProjGradedHom M c).toRingHom
          (Q.asHomogeneousIdeal).toIdeal =
          (x.1.asHomogeneousIdeal).toIdeal) ↔
      lineIndexOfGeneric M (lineComponentOf M x) = c := by
  constructor
  · rintro ⟨Q, hcomap⟩
    -- the kernel lies under the comap: x is on line c
    have honline : lineGenericIdeal M c ≤ x.1.asHomogeneousIdeal.toIdeal := by
      intro y hy
      rw [← hcomap]
      simp only [Ideal.mem_comap]
      show (blockProjQuotAt M c).toRingHom y ∈ Q.asHomogeneousIdeal.toIdeal
      -- R9-R09: state the vanishing at the toRingHom spelling (this file's own
      -- green :485-486 idiom), so `rw` finds the pattern in the shown goal.
      have h0 : (blockProjQuotAt M c).toRingHom y = 0 :=
        (mem_lineGenericIdeal_iff M c y).mp hy
      rw [h0]
      exact Submodule.zero_mem _
    -- the generic of line c is above x (strictly: the coheights differ)
    have hgen : (lineGenericPoint M c).asHomogeneousIdeal.toIdeal ≤
        x.1.asHomogeneousIdeal.toIdeal := by
      rw [lineGenericPoint_asIdeal]; exact honline
    have hle : x.1 ≤ (lineGenericPoint M c) :=
      (le_iff_ideal M x.1 (lineGenericPoint M c)).mpr hgen
    have hne : x.1 ≠ (lineGenericPoint M c) := by
      intro heq
      have h1 : Order.coheight x.1 =
          Order.coheight (lineGenericPoint M c) := by
        rw [heq]
      rw [x.2, lineGenericPoint_coheight] at h1
      simp at h1
    -- R9-R11a (run 323 :720 kill): the carrier's `LT` is the specialization
    -- preorder's OWN `lt` (`fun x y => y ⤳ x ∧ ¬x ⤳ y`, Topology/Defs/Filter),
    -- NOT `≤ ∧ ≠` — the second slot demands `¬(x.1 ⤳ lineGenericPoint)`, i.e.
    -- `¬(lineGenericPoint ≤ x.1)`; closed by the T0 antisymmetry of the
    -- specialization order against `hle` and the coheight mismatch `hne`.
    have hne' : ¬((lineGenericPoint M c) ≤ x.1) := by
      intro hle'
      exact hne (le_antisym hle hle')
    have hlt : x.1 < (lineGenericPoint M c) := ⟨hle, hne'⟩
    have hcomp : lineComponentOf M x =
        ⟨lineGenericPoint M c, lineGenericPoint_coheight M c⟩ :=
      (lineComponentOf_unique M x _ hlt).symm
    rw [hcomp]
    exact lineIndexOfGeneric_lineGenericPoint M c
  · intro hidx
    -- the component's generic point IS the c-th (by the index law)
    have hηpoint : (lineComponentOf M x).1 = lineGenericPoint M c := by
      rw [← hidx, lineIndexOfGeneric_spec]
    have habove : x.1 < (lineComponentOf M x).1 :=
      lineComponentOf_above M x
    rw [hηpoint] at habove
    have hgen : (lineGenericPoint M c).asHomogeneousIdeal.toIdeal ≤
        x.1.asHomogeneousIdeal.toIdeal :=
      (le_iff_ideal M x.1 (lineGenericPoint M c)).mp (le_of_lt habove)
    rw [lineGenericPoint_asIdeal] at hgen
    refine ⟨lineBlockEmbedding_pointOfOnLine M c x hgen, ?_⟩
    have htoI :
        (lineBlockEmbedding_pointOfOnLine M c x hgen).asHomogeneousIdeal.toIdeal =
          Ideal.map (blockProjGradedHom M c).toRingHom
            x.1.asHomogeneousIdeal.toIdeal :=
      HomogeneousIdeal.toIdeal_map _  -- R9-R09: the vintage signature is (f) {I} — ONE positional slot (CI run 323: `Function expected at toIdeal_map ?m.396`)
    rw [htoI]
    exact comap_map_eq_of_le_ker M c _ hgen

end GSTLineBlockEmbedding

end -- noncomputable section
