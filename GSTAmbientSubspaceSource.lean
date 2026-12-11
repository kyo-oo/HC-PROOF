import Mathlib
import GSTAmbientRankOneClosure

/-!
# WAVE 14 — LANE 14-b: THE AMBIENT LINEAR-SUBSPACE SOURCES

The honest codimension-`p` linear-subspace source at every ambient projective
world `projectiveWorld n`, for every `p ≤ n`:

* **§1 THE LINEAR-SUBSPACE IDEAL.**  `subspaceIdeal n p hp := span(x₀,…,x_{p-1})`
  inside the ambient homogeneous coordinate ring `MvPolynomial (Fin (n+1)) ℂ`,
  certified prime through the substitution `σ_p := aeval (subspaceVarFamily n p)`
  that kills exactly the first `p` variables: `ker σ_p = J_p` (the
  `sub_closedProjectorAt_mem` template of `GSTFiniteLinePointAlgebra.lean:511-529`,
  AlgHom/mkₐ form, section collapsed to `id`), so membership in `J_p` is decidable
  coordinate-wise (`mem_subspaceIdeal_iff`), primality is the two-goal substitution
  template (`lineGenericIdeal_isPrime` mirror), and homogeneity is the span-of-
  homogeneous-generators receipt (`Ideal.homogeneous_span`).
* **§2 THE PROJ POINT.**  `subspacePoint n p hp` — the generic point of
  `{x₀ = … = x_{p-1} = 0} ⊆ ℙⁿ`, assembled by the `separatorSuccessorPoint`
  pattern (`GSTClassicalHodgeProjectiveSeparatorSuccessorPoint.lean:183-210`):
  a homogeneous prime strictly inside the irrelevant ideal
  (`X_p ∉ J_p` because `σ_p X_p = X_p ≠ 0`).
* **§3 THE ORDER BRIDGE.**  The local mirror of
  `projective_le_iff_prime_reverse_le`
  (`GSTClassicalHodgeSeparatorRelativeCover.lean:45-56`): projective
  specialization is exactly reverse inclusion of the underlying homogeneous
  prime ideals — plus the strict tower step `η_{k+1} < η_k`.
* **§4 THE COHEIGHT BATTLE, CLOSED.**  `Order.coheight η_p = p`:
  LOWER: the strict tower `η_p < η_{p-1} < … < η_0` and one
  `Order.coheight_add_one_le` step per level off the coheight-0 base receipt
  (the generic point of the whole space is maximal, `IsMax` by the bridge and
  ideal antisymmetry);  UPPER: every strict ascending series reflects through
  the bridge into a strictly descending chain of prime ideals from `J_p`, each
  strict descent strictly drops the height
  (`Ideal.height_strict_mono_of_isPrime_of_isPrime`, `FiniteHeight` inferable in
  the Noetherian polynomial ring), and the top height is at most `p` by Krull's
  card bound (`Ideal.height_le_card_of_mem_minimalPrimes_span_finset`) because
  `J_p` is minimal over itself
  (`Ideal.minimalPrimes_eq_subsingleton_self`) and is the span of the `p` killed
  variables.  Both bounds are new mathematics of this lane; every ingredient is
  a CI-green corpus piece or a pinned Mathlib lemma.
* **§5 THE NATIVE SUBSPACE CYCLE.**  `ambientSubspaceCycle n p hp :=
  codimensionPointCycle (projectiveWorld n).X p ⟨η_p, coheight⟩` — the honest
  `[ℙ^{n-p}]` source cycle, a genuine native codimension-`p` cycle of the
  ambient world (the `projectiveWorld_carrier` rfl bridge).
* **§6 THE DERIVED AMBIENT ROWS.**  The constructed subspace cycle feeds the
  lane-14-a rank-one rows' seed parameter: at every `(n, p)` with `p ≤ n`, under
  the three clean named inputs of the wave-14 record — `hbg` (the wave-9
  pure-(p,p) bigrading identification), `hne` (the nonvanishing of the
  constructed subspace cycle's class, the named classical input of the
  reduced-trace front), `hrank` (the Betti one-dimensionality of the honest
  degree-`2p` fiber) — the ambient chart closes on BOTH routes: the monogenic
  certificate AND the full `LiveCapacityChart` of gate C-2.  Nothing is assumed
  hidden; the remaining classical debt of the ambient higher-weight program is
  isolated exactly at `hrank` and `hne` (the reduced one-weight trace route is
  the named candidate for the latter).

Every theorem below is a composition of CI-green pieces, pinned Mathlib
lemmas, or new content proved here from them; ZERO placeholder tokens, ZERO
kernel-bridging tactics, ZERO new axioms.
-/

set_option maxHeartbeats 400000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional
open GSTCanonicalGenuineFamily
open GSTUniversalGenuineClosure
open GSTStratificationGate
open GSTLiveChartCollapse
open GSTAmbientSuccessorFoldSupply
open GSTAmbientRankOneClosure
open GSTProjectiveHodgeBigrading
open GSTNativeCodimensionCyclePresentation
open TopologicalSpace

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] specializationOrder

namespace GSTAmbientSubspaceSource

/-! ## §1 The substitution and the linear-subspace ideal -/

abbrev subspaceRing (n : ℕ) : Type := MvPolynomial (Fin (n + 1)) ℂ

def subspaceIdeal (n p : ℕ) (hp : p ≤ n) : Ideal (subspaceRing n) :=
  Ideal.span (Set.range fun i : Fin p => (MvPolynomial.X ⟨i.val, by omega⟩ : subspaceRing n))

def subspaceVarFamily (n p : ℕ) : Fin (n + 1) → subspaceRing n :=
  fun a => if a.val < p then 0 else (MvPolynomial.X a : subspaceRing n)

/-- σ_p — the substitution killing the first p variables (the green corpus's
`aeval` route, so the quotient congruence below is algebraic). -/
def subspaceProj (n p : ℕ) : subspaceRing n →ₐ[ℂ] subspaceRing n :=
  MvPolynomial.aeval (subspaceVarFamily n p)

theorem subspaceProj_X_lt (n p : ℕ) {a : Fin (n + 1)} (ha : a.val < p) :
    subspaceProj n p (MvPolynomial.X a) = 0 := by
  rw [subspaceProj, MvPolynomial.aeval_X, subspaceVarFamily, if_pos ha]

theorem subspaceProj_X_ge (n p : ℕ) {a : Fin (n + 1)} (ha : ¬ a.val < p) :
    subspaceProj n p (MvPolynomial.X a) = MvPolynomial.X a := by
  rw [subspaceProj, MvPolynomial.aeval_X, subspaceVarFamily, if_neg ha]

theorem mem_subspaceIdeal_of_var {n p : ℕ} (hp : p ≤ n) {a : Fin (n + 1)}
    (ha : a.val < p) : (MvPolynomial.X a : subspaceRing n) ∈ subspaceIdeal n p hp := by
  refine Ideal.subset_span ⟨(⟨a.val, ha⟩ : Fin p), ?_⟩
  show (MvPolynomial.X ⟨a.val, by omega⟩ : subspaceRing n)
      = (MvPolynomial.X a : subspaceRing n)
  rfl

theorem subspaceIdeal_le_ker (n p : ℕ) (hp : p ≤ n) :
    subspaceIdeal n p hp ≤ RingHom.ker (subspaceProj n p) := by
  rw [subspaceIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  simp only [RingHom.mem_ker]
  exact subspaceProj_X_lt n p i.isLt

/-- THE KEYSTONE CONGRUENCE (the `sub_closedProjectorAt_mem` template,
AlgHom/mkₐ form, section := id): every polynomial is congruent to its
variable-killing substitution modulo the subspace ideal. -/
theorem sub_subspaceProj_mem (n p : ℕ) (hp : p ≤ n) (q : subspaceRing n) :
    q - subspaceProj n p q ∈ subspaceIdeal n p hp := by
  have hagree : (Ideal.Quotient.mkₐ ℂ (subspaceIdeal n p hp)).comp
      (subspaceProj n p) =
      (Ideal.Quotient.mkₐ ℂ (subspaceIdeal n p hp)) := by
    refine MvPolynomial.algHom_ext fun a => ?_
    rw [AlgHom.comp_apply]
    by_cases h : a.val < p
    · rw [subspaceProj_X_lt n p h]
      exact (Ideal.Quotient.eq (I := subspaceIdeal n p hp)).mpr
        (show (0 : subspaceRing n) - (MvPolynomial.X a : subspaceRing n) ∈
            subspaceIdeal n p hp by
          rw [zero_sub]
          exact Submodule.neg_mem _ (mem_subspaceIdeal_of_var hp h))
    · rw [subspaceProj_X_ge n p h]
  have happ := DFunLike.congr_fun hagree q
  rw [AlgHom.comp_apply] at happ
  have hz : (Ideal.Quotient.mkₐ ℂ (subspaceIdeal n p hp))
      (q - subspaceProj n p q) = 0 := by
    rw [map_sub, ← happ, sub_self]
  rw [← map_zero (Ideal.Quotient.mkₐ ℂ (subspaceIdeal n p hp))] at hz
  have hmem := (Ideal.Quotient.eq (I := subspaceIdeal n p hp)).mp hz
  rwa [sub_zero] at hmem

theorem ker_subspaceProj (n p : ℕ) (hp : p ≤ n) :
    RingHom.ker (subspaceProj n p) = subspaceIdeal n p hp := by
  apply le_antisymm
  · intro t ht
    simp only [RingHom.mem_ker] at ht
    have hcongr := sub_subspaceProj_mem n p hp t
    rwa [ht, sub_zero] at hcongr
  · exact subspaceIdeal_le_ker n p hp

theorem mem_subspaceIdeal_iff (n p : ℕ) (hp : p ≤ n) (q : subspaceRing n) :
    q ∈ subspaceIdeal n p hp ↔ subspaceProj n p q = 0 := by
  rw [← ker_subspaceProj n p hp]; exact RingHom.mem_ker

theorem subspaceIdeal_isPrime (n p : ℕ) (hp : p ≤ n) :
    (subspaceIdeal n p hp).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : subspaceRing n) ∈ subspaceIdeal n p hp := by
      rw [htop]; trivial
    have hz := (mem_subspaceIdeal_iff n p hp 1).mp h1
    rw [map_one] at hz
    exact one_ne_zero hz
  · intro x y hxy
    have hx : subspaceProj n p (x * y) = 0 :=
      (mem_subspaceIdeal_iff n p hp _).mp hxy
    rw [map_mul, mul_eq_zero] at hx
    rcases hx with h | h
    · exact Or.inl ((mem_subspaceIdeal_iff n p hp _).mpr h)
    · exact Or.inr ((mem_subspaceIdeal_iff n p hp _).mpr h)

theorem subspaceIdeal_isHomogeneous (n p : ℕ) (hp : p ≤ n) :
    (subspaceIdeal n p hp).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) := by
  refine Ideal.homogeneous_span _ _ fun q hq => ?_
  obtain ⟨i, rfl⟩ := hq
  exact ⟨1, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    (MvPolynomial.isHomogeneous_X ℂ _)⟩

theorem X_p_not_mem_subspaceIdeal (n p : ℕ) (hp : p ≤ n) :
    (MvPolynomial.X ⟨p, by omega⟩ : subspaceRing n) ∉ subspaceIdeal n p hp := by
  intro hmem
  have hz := (mem_subspaceIdeal_iff n p hp _).mp hmem
  rw [subspaceProj_X_ge n p (by simp)] at hz
  exact MvPolynomial.X_ne_zero (s := (⟨p, by omega⟩ : Fin (n + 1))) hz

/-! ## §2 The projective point of the subspace -/

/-- The linear-subspace generic point of ℙⁿ, as a point of Proj. -/
noncomputable def subspacePoint (n : ℕ) (p : ℕ) (hp : p ≤ n) : projectiveSpace n where
  asHomogeneousIdeal := ⟨subspaceIdeal n p hp, subspaceIdeal_isHomogeneous n p hp⟩
  isPrime := subspaceIdeal_isPrime n p hp
  not_irrelevant_le := by
    intro hbad
    have h1 : (HomogeneousIdeal.irrelevant (ProjectiveGrading n)).toIdeal ≤
        subspaceIdeal n p hp := hbad
    have hx : (MvPolynomial.X ⟨p, by omega⟩ : subspaceRing n) ∈
        (ProjectiveGrading n) 1 :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X ℂ _)
    have hmem : (MvPolynomial.X ⟨p, by omega⟩ : subspaceRing n) ∈ subspaceIdeal n p hp :=
      h1 (HomogeneousIdeal.mem_irrelevant_of_mem (ProjectiveGrading n)
        (x := (MvPolynomial.X ⟨p, by omega⟩ : subspaceRing n))
        (by omega : (0 : ℕ) < 1) hx)
    exact X_p_not_mem_subspaceIdeal n p hp hmem

theorem subspacePoint_asHomogeneousIdeal_toIdeal (n : ℕ) (p : ℕ) (hp : p ≤ n) :
    (subspacePoint n p hp).asHomogeneousIdeal.toIdeal = subspaceIdeal n p hp := rfl

/-! ## §3 The order bridge (local mirror, Mathlib-only) -/

theorem subspacePoint_le_iff (n : ℕ) {a b : projectiveSpace n} :
    a ≤ b ↔ b.asHomogeneousIdeal.toIdeal ≤ a.asHomogeneousIdeal.toIdeal := by
  rw [specializationOrder_iff_specializes]
  have key : ∀ (a b : ProjectiveSpectrum (ProjectiveGrading n)),
      a ∈ closure ({b} : Set (ProjectiveSpectrum (ProjectiveGrading n))) ↔
        b.asHomogeneousIdeal.toIdeal ≤ a.asHomogeneousIdeal.toIdeal := by
    intro a b
    rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      ProjectiveSpectrum.vanishingIdeal_singleton]
    exact ProjectiveSpectrum.mem_zeroLocus _ _ _
  exact key a b

/-- **THE STRICT TOWER STEP.**  `η_{k+1} < η_k`: the smaller subspace ideal
strictly contains the bigger one's variables, and the two points are distinct
because `x_k` dies under `σ_p` but survives under `σ_k`. -/
theorem subspacePoint_lt_of_ideal_lt (n : ℕ) {k p : ℕ} (hk : k ≤ n) (hp : p ≤ n)
    (hkp : k < p) : subspacePoint n p hp < subspacePoint n k hk := by
  have hle : subspacePoint n p hp ≤ subspacePoint n k hk := by
    rw [subspacePoint_le_iff, subspacePoint_asHomogeneousIdeal_toIdeal,
      subspacePoint_asHomogeneousIdeal_toIdeal, subspaceIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact mem_subspaceIdeal_of_var hp (lt_trans i.isLt hkp)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have h1 : (subspacePoint n p hp).asHomogeneousIdeal.toIdeal
      = (subspacePoint n k hk).asHomogeneousIdeal.toIdeal := by rw [heq]
  rw [subspacePoint_asHomogeneousIdeal_toIdeal,
    subspacePoint_asHomogeneousIdeal_toIdeal] at h1
  have hmem : (MvPolynomial.X ⟨k, by omega⟩ : subspaceRing n) ∈ subspaceIdeal n p hp :=
    mem_subspaceIdeal_of_var hp hkp
  rw [h1] at hmem
  have hz := (mem_subspaceIdeal_iff n k hk _).mp hmem
  rw [subspaceProj_X_ge n k (by simp)] at hz
  exact MvPolynomial.X_ne_zero (s := (⟨k, by omega⟩ : Fin (n + 1))) hz

/-! ## §4a The lower-bound weapons -/

/-- The generic point's ideal is `⊥`: spanning the empty `Fin 0`-indexed
variable family. -/
theorem subspaceIdeal_eq_bot (n : ℕ) (hp0 : 0 ≤ n) :
    subspaceIdeal n 0 hp0 = ⊥ :=
  le_antisymm (by rw [subspaceIdeal, Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact Fin.elim0 i)
    bot_le

/-- **THE COHEIGHT-ZERO RECEIPT AT THE AMBIENT GENERIC POINT.**
The generic point of the whole space is maximal in the specialization order:
anything above it has homogeneous prime ideal contained in the generic point's
ideal `⊥`, hence equal to `⊥`, hence the same homogeneous ideal, hence the same
point. -/
theorem subspacePoint_coheight_zero (n : ℕ) (hp0 : 0 ≤ n) :
    Order.coheight (subspacePoint n 0 hp0) = 0 := by
  refine Order.coheight_eq_zero.mpr (fun z hle => ?_)
  have hzle : z.asHomogeneousIdeal.toIdeal ≤
      (subspacePoint n 0 hp0).asHomogeneousIdeal.toIdeal :=
    (subspacePoint_le_iff n).mp hle
  rw [subspacePoint_asHomogeneousIdeal_toIdeal n 0 hp0, subspaceIdeal_eq_bot n hp0] at hzle
  have hzbot : z.asHomogeneousIdeal.toIdeal = ⊥ := le_bot_iff.mp hzle
  have hI : z.asHomogeneousIdeal = (subspacePoint n 0 hp0).asHomogeneousIdeal :=
    HomogeneousIdeal.ext (by
      rw [subspacePoint_asHomogeneousIdeal_toIdeal n 0 hp0, subspaceIdeal_eq_bot n hp0]
      exact hzbot)
  rw [ProjectiveSpectrum.ext hI]

/-- **THE LOWER BOUND OF THE BATTLE.**  For every `p ≤ n` the codimension-`p`
subspace point has coheight at least `p`: successor induction climbing the
strict tower `η_{k+1} < η_k < … < η_0`, one `Order.coheight_add_one_le` step
per level, off the coheight-0 base receipt. -/
theorem subspacePoint_coheight_ge (n : ℕ) : ∀ p : ℕ, ∀ hp : p ≤ n,
    (p : ℕ∞) ≤ Order.coheight (subspacePoint n p hp) := by
  intro p
  induction p with
  | zero =>
    intro hp
    rw [Nat.cast_zero, subspacePoint_coheight_zero n hp]
  | succ k ih =>
    intro hp
    have hk : k ≤ n := by omega
    have hlt : subspacePoint n (k + 1) hp < subspacePoint n k hk :=
      subspacePoint_lt_of_ideal_lt n hk hp (Nat.lt_succ_self k)
    have hstep : Order.coheight (subspacePoint n k hk) + 1 ≤
        Order.coheight (subspacePoint n (k + 1) hp) :=
      Order.coheight_add_one_le hlt
    have hih := ih hk
    have hmid : (k : ℕ∞) + 1 ≤ Order.coheight (subspacePoint n k hk) + 1 := by
      gcongr
    have hplus : (k : ℕ∞) + 1 ≤ Order.coheight (subspacePoint n (k + 1) hp) :=
      hmid.trans hstep
    rw [Nat.cast_succ]
    exact hplus

/-! ## §4b The upper-bound weapons -/

open scoped Classical in
/-- The finset of the killed variables `x₀, …, x_{p-1}` whose span is `J_p`. -/
noncomputable def subspaceVarFinset (n p : ℕ) (hp : p ≤ n) :
    Finset (subspaceRing n) :=
  Finset.univ.image
    fun i : Fin p => (MvPolynomial.X ⟨i.val, by omega⟩ : subspaceRing n)

/-- The subspace ideal is exactly the span of the variable finset. -/
theorem span_subspaceVarFinset (n p : ℕ) (hp : p ≤ n) :
    Ideal.span ((subspaceVarFinset n p hp : Finset (subspaceRing n)) :
      Set (subspaceRing n)) = subspaceIdeal n p hp := by
  have hset : ((subspaceVarFinset n p hp : Finset (subspaceRing n)) :
      Set (subspaceRing n)) =
      Set.range fun i : Fin p => (MvPolynomial.X ⟨i.val, by omega⟩ : subspaceRing n) := by
    simp [subspaceVarFinset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [hset]
  rfl

/-- **SELF-MINIMALITY.**  A prime is a minimal prime over itself (the
ready-made Mathlib singleton receipt). -/
theorem subspaceIdeal_mem_minimalPrimes_self (n p : ℕ) (hp : p ≤ n) :
    subspaceIdeal n p hp ∈ (subspaceIdeal n p hp).minimalPrimes := by
  haveI : (subspaceIdeal n p hp).IsPrime := subspaceIdeal_isPrime n p hp
  have h : (subspaceIdeal n p hp).minimalPrimes = {subspaceIdeal n p hp} :=
    Ideal.minimalPrimes_eq_subsingleton_self
  rw [h]
  exact Set.mem_singleton_iff.mpr rfl

/-- Self-minimality in the finset-span form required by the Krull card bound. -/
theorem subspaceIdeal_mem_minimalPrimes_span_finset (n p : ℕ) (hp : p ≤ n) :
    subspaceIdeal n p hp ∈
      (Ideal.span ((subspaceVarFinset n p hp : Finset (subspaceRing n)) :
        Set (subspaceRing n))).minimalPrimes := by
  rw [span_subspaceVarFinset n p hp]
  exact subspaceIdeal_mem_minimalPrimes_self n p hp

/-- The variable finset has at most `p` elements. -/
theorem subspaceVarFinset_card_le (n p : ℕ) (hp : p ≤ n) :
    (subspaceVarFinset n p hp).card ≤ p := by
  have h1 : (subspaceVarFinset n p hp).card ≤ (Finset.univ : Finset (Fin p)).card := by
    simp only [subspaceVarFinset]
    exact Finset.card_image_le
  have h2 : (Finset.univ : Finset (Fin p)).card ≤ p := by simp
  exact le_trans h1 h2

/-- **KRULL CARD BOUND FOR THE SUBSPACE IDEAL.**  `J_p` is minimal over the
`p`-element variable finset, so its height is at most `p`. -/
theorem subspaceIdeal_height_le (n p : ℕ) (hp : p ≤ n) :
    (subspaceIdeal n p hp).height ≤ (p : ℕ∞) :=
  le_trans
    (Ideal.height_le_card_of_mem_minimalPrimes_span_finset
      (subspaceIdeal_mem_minimalPrimes_span_finset n p hp))
    (ENat.natCast_le_natCast.mpr (subspaceVarFinset_card_le n p hp))

/-- A strict specialization ascent is a strict reverse inclusion of the
underlying homogeneous prime ideals. -/
theorem point_lt_ideal_lt (n : ℕ) {a b : projectiveSpace n} (hab : a < b) :
    b.asHomogeneousIdeal.toIdeal < a.asHomogeneousIdeal.toIdeal := by
  refine lt_of_le_of_ne ((subspacePoint_le_iff n).mp hab.le) ?_
  intro hI
  exact hab.ne (ProjectiveSpectrum.ext (HomogeneousIdeal.ext hI)).symm

/-- **THE UPPER BOUND OF THE BATTLE.**  Every strict ascending series starting
at the subspace point has length at most `p`: it reflects into a strictly
descending chain of prime ideals from `J_p`, each strict step strictly drops
the height, and the top height is at most `p` by Krull while heights are
nonnegative.  The point-index transports ride `congrArg` (never a rewrite on
the Fin index, whose motive would see through the scheme-point coercion). -/
theorem subspacePoint_coheight_le (n : ℕ) (p : ℕ) (hp : p ≤ n) :
    Order.coheight (subspacePoint n p hp) ≤ (p : ℕ∞) := by
  refine Order.coheight_le ?_
  intro s hs
  have hI0 : (s.toFun (⟨0, Nat.succ_pos s.length⟩ : Fin (s.length + 1)) :
      projectiveSpace n).asHomogeneousIdeal.toIdeal = subspaceIdeal n p hp := by
    have hpt : (s.toFun (⟨0, Nat.succ_pos s.length⟩ : Fin (s.length + 1)) :
        projectiveSpace n) = subspacePoint n p hp := hs
    rw [hpt]
    exact subspacePoint_asHomogeneousIdeal_toIdeal n p hp
  have hdesc : ∀ j : Fin s.length,
      (s.toFun j.succ).asHomogeneousIdeal.toIdeal <
        (s.toFun j.castSucc).asHomogeneousIdeal.toIdeal :=
    fun j => point_lt_ideal_lt n (s.step j)
  have hdrop : ∀ j : Fin s.length,
      (s.toFun j.succ).asHomogeneousIdeal.toIdeal.height <
        (s.toFun j.castSucc).asHomogeneousIdeal.toIdeal.height := by
    intro j
    haveI : ((s.toFun j.castSucc).asHomogeneousIdeal.toIdeal).IsPrime :=
      (s.toFun j.castSucc).isPrime
    haveI : ((s.toFun j.succ).asHomogeneousIdeal.toIdeal).IsPrime :=
      (s.toFun j.succ).isPrime
    haveI : ((s.toFun j.castSucc).asHomogeneousIdeal.toIdeal).FiniteHeight :=
      by infer_instance
    haveI : ((s.toFun j.succ).asHomogeneousIdeal.toIdeal).FiniteHeight :=
      by infer_instance
    exact Ideal.height_strict_mono_of_isPrime_of_isPrime (hdesc j)
  have key : ∀ m : ℕ, m ≤ s.length → ∀ j : Fin (s.length + 1), j.val = m →
      ((m : ℕ∞) + (s.toFun j).asHomogeneousIdeal.toIdeal.height ≤
        (subspaceIdeal n p hp).height) := by
    intro m
    induction m with
    | zero =>
      intro _ j hj
      have hj0 : j = (⟨0, Nat.succ_pos s.length⟩ : Fin (s.length + 1)) := by
        refine Fin.ext ?_
        simpa using hj
      rw [hj0, hI0, Nat.cast_zero, zero_add]
    | succ m ih =>
      intro hm j hjm
      have hm' : m < s.length := Nat.lt_of_succ_le hm
      have hIH := ih (Nat.le_of_lt hm')
        (⟨m, by omega⟩ : Fin (s.length + 1)) rfl
      have hj' : j = (⟨m, hm'⟩ : Fin s.length).succ := by
        refine Fin.ext ?_
        rw [Fin.val_succ]
        simpa using hjm
      have hcs : (⟨m, hm'⟩ : Fin s.length).castSucc =
          (⟨m, by omega⟩ : Fin (s.length + 1)) := by
        refine Fin.ext ?_
        simp
      have hstepm : (s.toFun ((⟨m, hm'⟩ : Fin s.length).succ)).asHomogeneousIdeal.toIdeal.height <
          (s.toFun ((⟨m, hm'⟩ : Fin s.length).castSucc)).asHomogeneousIdeal.toIdeal.height :=
        hdrop ⟨m, hm'⟩
      have e1 : s.toFun j = s.toFun ((⟨m, hm'⟩ : Fin s.length).succ) := by rw [hj']
      have e2 : s.toFun ((⟨m, hm'⟩ : Fin s.length).castSucc) =
          s.toFun (⟨m, by omega⟩ : Fin (s.length + 1)) := by rw [hcs]
      have c1 : (s.toFun j).asHomogeneousIdeal.toIdeal.height =
          (s.toFun ((⟨m, hm'⟩ : Fin s.length).succ)).asHomogeneousIdeal.toIdeal.height :=
        congrArg (fun x => x.asHomogeneousIdeal.toIdeal.height) e1
      have c2 : (s.toFun ((⟨m, hm'⟩ : Fin s.length).castSucc)).asHomogeneousIdeal.toIdeal.height =
          (s.toFun (⟨m, by omega⟩ : Fin (s.length + 1))).asHomogeneousIdeal.toIdeal.height :=
        congrArg (fun x => x.asHomogeneousIdeal.toIdeal.height) e2
      have h1 : (s.toFun j).asHomogeneousIdeal.toIdeal.height + 1 ≤
          (s.toFun (⟨m, by omega⟩ : Fin (s.length + 1))).asHomogeneousIdeal.toIdeal.height := by
        rw [c1, ← c2]
        exact Order.add_one_le_of_lt hstepm
      have hmono : (m : ℕ∞) + ((s.toFun j).asHomogeneousIdeal.toIdeal.height + 1) ≤
          (m : ℕ∞) +
            (s.toFun (⟨m, by omega⟩ : Fin (s.length + 1))).asHomogeneousIdeal.toIdeal.height := by
        gcongr
      rw [Nat.cast_succ]
      have hre : ((m : ℕ∞) + 1 + (s.toFun j).asHomogeneousIdeal.toIdeal.height) =
          ((m : ℕ∞) + ((s.toFun j).asHomogeneousIdeal.toIdeal.height + 1)) := by ac_rfl
      rw [hre]
      exact hmono.trans hIH
  have hlast := key s.length (Nat.le_refl s.length)
    (⟨s.length, by omega⟩ : Fin (s.length + 1)) rfl
  have hL : (s.length : ℕ∞) ≤
      (s.length : ℕ∞) +
        (s.toFun (⟨s.length, by omega⟩ : Fin (s.length + 1))).asHomogeneousIdeal.toIdeal.height := by
    calc (s.length : ℕ∞) ≤ (s.length : ℕ∞) + 0 := by rw [add_zero]
      _ ≤ (s.length : ℕ∞) +
          (s.toFun (⟨s.length, by omega⟩ : Fin (s.length + 1))).asHomogeneousIdeal.toIdeal.height := by
          gcongr
          exact zero_le
  exact (hL.trans hlast).trans (subspaceIdeal_height_le n p hp)

/-- **THE COHEIGHT BATTLE, CLOSED.**  The linear-subspace generic point of
`{x₀ = … = x_{p-1} = 0} ⊆ ℙⁿ` has coheight exactly `p`: lower bound the strict
tower, upper bound the Krull height chain (the ℕ-level antisymmetry route of
the corpus-green `lineClosedPointAt_coheight` closing). -/
theorem subspacePoint_coheight (n : ℕ) (p : ℕ) (hp : p ≤ n) :
    Order.coheight (subspacePoint n p hp) = p := by
  have hupper := subspacePoint_coheight_le n p hp
  have hlower := subspacePoint_coheight_ge n p hp
  have hne : Order.coheight (subspacePoint n p hp) ≠ ⊤ := by
    intro htop
    rw [htop] at hupper
    exact absurd hupper (by simp)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  rw [← hm] at hupper hlower ⊢
  have hu : m ≤ p := ENat.natCast_le_natCast.mp hupper
  have hl : p ≤ m := ENat.natCast_le_natCast.mp hlower
  exact congrArg ((↑) : ℕ → ℕ∞) (le_antisymm (α := ℕ) hu hl)

/-! ## §5 The CodimensionPoint and the native subspace cycle -/

/-- The codimension-`p` point certificate: the subspace generic point with its
exact coheight. -/
noncomputable def ambientSubspaceCodimensionPoint (n : ℕ) (p : ℕ) (hp : p ≤ n) :
    CodimensionPoint (projectiveWorld n).X p :=
  ⟨subspacePoint n p hp, subspacePoint_coheight n p hp⟩

/-- **THE NATIVE SUBSPACE CYCLE.**  The honest `[ℙ^{n-p}]` source cycle at the
ambient world: a genuine native codimension-`p` cycle supported at the
subspace generic point. -/
noncomputable def ambientSubspaceCycle (n : ℕ) (p : ℕ) (hp : p ≤ n) :
    codimensionCycles (projectiveWorld n).X p :=
  codimensionPointCycle (projectiveWorld n).X p (ambientSubspaceCodimensionPoint n p hp)

/-! ## §6 The derived ambient rows (the subspace cycle feeds the lane-14-a engines) -/

/-- The ambient chart-Hodge row at the constructed subspace cycle: under the
three named inputs (`hbg`, `hne`, `hrank`), every rational Hodge class of the
chart is the class of a rational multiple of the subspace cycle. -/
theorem canonical_ambient_subspace_chartHodge (n : ℕ) (p : ℕ) (hp : p ≤ n)
    (inp : ClassicalG0Inputs)
    (hbg : inp.hodgeBigrading (projectiveWorld n) p = purePPBigrading _ p)
    (hne : (canonicalGenuineFamilyOf inp (projectiveWorld n)).cycleClass p
      (ambientSubspaceCycle n p hp) ≠ 0)
    (hrank : Module.finrank ℚ (ClassicalHodgeFiber (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) p) = 1) :
    ChartHodgeStatement (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) p :=
  canonical_ambient_chartHodge_of_rank_one hbg (ambientSubspaceCycle n p hp) hne hrank

/-- The ambient monogenic-certificate row at the constructed subspace cycle. -/
theorem canonical_ambient_subspace_cyclic (n : ℕ) (p : ℕ) (hp : p ≤ n)
    (inp : ClassicalG0Inputs)
    (hbg : inp.hodgeBigrading (projectiveWorld n) p = purePPBigrading _ p)
    (hne : (canonicalGenuineFamilyOf inp (projectiveWorld n)).cycleClass p
      (ambientSubspaceCycle n p hp) ≠ 0)
    (hrank : Module.finrank ℚ (ClassicalHodgeFiber (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) p) = 1) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) p, C.IsKrylovCyclic :=
  canonical_ambient_cyclic_of_rank_one hbg (ambientSubspaceCycle n p hp) hne hrank

/-- **THE AMBIENT SUBSPACE LIVE-CAPACITY-CHART ROW.**  Under the same three
named inputs, the full cardinal-capacity configuration of gate C-2 is DERIVED
at the subspace chart — the per-chart instance of the C-2 discharge shape at
every `1 ≤ p ≤ n`, with every premise explicit and nothing assumed hidden. -/
theorem canonical_ambient_subspace_liveCapacityChart (n : ℕ) (p : ℕ) (hp : p ≤ n)
    (inp : ClassicalG0Inputs)
    (hbg : inp.hodgeBigrading (projectiveWorld n) p = purePPBigrading _ p)
    (hne : (canonicalGenuineFamilyOf inp (projectiveWorld n)).cycleClass p
      (ambientSubspaceCycle n p hp) ≠ 0)
    (hrank : Module.finrank ℚ (ClassicalHodgeFiber (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) p) = 1) :
    LiveCapacityChart (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) p :=
  canonical_ambient_liveCapacityChart_of_rank_one hbg (ambientSubspaceCycle n p hp) hne hrank

/-! ## Receipts (zero placeholder tokens, zero kernel-bridging tactics) -/

#check subspaceIdeal
#check subspaceProj
#check subspacePoint
#check subspaceVarFinset
#check ambientSubspaceCodimensionPoint
#check ambientSubspaceCycle
#print axioms subspaceProj_X_lt
#print axioms subspaceProj_X_ge
#print axioms mem_subspaceIdeal_of_var
#print axioms subspaceIdeal_le_ker
#print axioms sub_subspaceProj_mem
#print axioms ker_subspaceProj
#print axioms mem_subspaceIdeal_iff
#print axioms subspaceIdeal_isPrime
#print axioms subspaceIdeal_isHomogeneous
#print axioms X_p_not_mem_subspaceIdeal
#print axioms subspacePoint_asHomogeneousIdeal_toIdeal
#print axioms subspacePoint_le_iff
#print axioms subspacePoint_lt_of_ideal_lt
#print axioms subspaceIdeal_eq_bot
#print axioms subspacePoint_coheight_zero
#print axioms subspacePoint_coheight_ge
#print axioms span_subspaceVarFinset
#print axioms subspaceIdeal_mem_minimalPrimes_self
#print axioms subspaceIdeal_mem_minimalPrimes_span_finset
#print axioms subspaceVarFinset_card_le
#print axioms subspaceIdeal_height_le
#print axioms point_lt_ideal_lt
#print axioms subspacePoint_coheight_le
#print axioms subspacePoint_coheight
#print axioms canonical_ambient_subspace_chartHodge
#print axioms canonical_ambient_subspace_cyclic
#print axioms canonical_ambient_subspace_liveCapacityChart

end GSTAmbientSubspaceSource

end -- noncomputable section

/-!
MODULE STATUS (Wave 14, lane 14-b — the ambient linear-subspace sources).
New content: the linear-subspace ideal machinery (`subspaceIdeal`, the `aeval`
substitution `subspaceProj`, the keystone congruence, primality, homogeneity),
the Proj point (`subspacePoint`), the order-bridge mirror + the strict tower
step, THE COHEIGHT BATTLE (`subspacePoint_coheight` — the tower lower bound and
the Krull height chain upper bound, both proved here from pinned Mathlib +
CI-green corpus pieces), the native subspace cycle (`ambientSubspaceCycle`, the
honest `[ℙ^{n-p}]` source), and the derived ambient rows feeding the lane-14-a
engines (chart-Hodge, monogenic certificate, and the full `LiveCapacityChart`
of gate C-2 at every `p ≤ n`, conditional on exactly the three named inputs
`hbg`/`hne`/`hrank`).  ZERO placeholder tokens, ZERO kernel-bridging tactics,
ZERO new axioms; expected axiom set for every `#print axioms` receipt above:
`[propext, Classical.choice, Quot.sound]`.

REPAIR-ROUND SCARS (round 1, run 48706767382): the beta-redex rewrite of the
range-lambda (close by `show` + `rfl` instead of `rw`); the quotient-congruence
keystone restated in the corpus's AlgHom/mkₐ form (the green
`sub_closedProjectorAt_mem` template, killing the constants leg); the
Fin-literal omega counterexamples (the wave-13 era-scar: `(by simp)` for
`¬(⟨k,_⟩ : Fin _).val < k` goals, never omega); self-minimality via the
ready-made `Ideal.minimalPrimes_eq_subsingleton_self` (never an anonymous
`Mem.minimalPrimes` constructor — its elaboration picks up stuck GradedRing
metavariables); the point-index transports in the series chain ride `congrArg`
(never a rewrite on the Fin index — the scheme-point coercion breaks the
rewrite motive); the additive lifts via `gcongr` (never `add_le_add_left`/
`add_le_add_right`, whose left/right orientation in this Mathlib generation is
nonstandard); the antisymmetry closing at the ℕ level through
`ENat.ne_top_iff_exists` (the corpus-green `lineClosedPointAt_coheight` idiom —
never `le_antisymm` at the ℕ∞ level, where the two bounds can carry different
LE-instance spellings).

REGISTRATION NOTE for the push protocol (WAVE2 §P): registered as a NEW ROOT of
`GSTHodgeProofSpineLib` (appended `"GSTAmbientSubspaceSource"` after
`"GSTAmbientRankOneClosure"` in the lakefile roots list) with the module
inventory regenerated (scripts/gst-proof/import-map.py) in the SAME commit.
The import cone here is Mathlib + the wave-14 cone
(GSTAmbientRankOneClosure); no new module enters any checked lane's closure.
Named next strikes: the reduced one-weight trace route for `hne`
(cycleClass_ne_zero_of_effective_presentation at the subspace cycle), the
Betti `hrank` rows (the ambient cohomology computation), and the
coordinate-swap endomorphism (lane 14-c).
-/
