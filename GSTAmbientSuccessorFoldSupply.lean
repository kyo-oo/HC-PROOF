/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTLiveChartCollapse
import GSTAmbientWeightZeroAugmentation
import GSTOrbitTrapFirewall

/-!
# WAVE 13 — LANE 13-a: THE SUCCESSOR-FOLD SUPPLY FRONT OPENED

The wave-12 collapse isolated gate C-2's entire remaining content to two
faces: the chart-level Hodge statement and the realized successor-fold
operator supply `successorFold n b b.coord ∈ span(...)`.  At the moment of
the wave-12 record the supply face was EMPTY: every one of the ten corpus
occurrences of that membership is a HYPOTHESIS, and no module proves it at
any chart.  This lane opens the supply front:

* **THE FREE RANK-ONE SUPPLY** (`successorFold_rank_one_eq_zero`,
  `successorFold_rank_one_mem_span`).  At a chart whose fiber basis has a
  single vector (`d = 0`), the successor fold is the ZERO operator — its dite
  branch `i.val + 1 < 0 + 1` is false at the unique index — and the zero
  operator lies in every realized-letter span.  The first PROVED
  supply-membership theorems of the corpus.  This retires the supply face
  unconditionally at every rank-one chart.

* **THE COARSEST-WORLD BUNDLE, GENERIC** (`vacuous_return_law_coarsest`,
  `coarsest_capacity_of_top`).  At the wave-12 coarsest world structure with
  the constant world family at a submodule `A`, the return law is vacuous
  for every `A`, and at `A = ⊤` the ternary recurrent-label population
  contains the full ternary residue space (`3 ^ 1` labels, all recurrent),
  so the rank-one capacity inequality `3 ^ 0 < |labels|` holds.  Both pieces
  are abstract module lemmas, reusable at every chart.

* **THE AMBIENT WEIGHT-ZERO CAPACITY CONFIGURATION, DERIVED**
  (`canonicalAmbientWeightZeroFiberBasis`,
  `ambientZeroChartDatumWeightZeroFiberBasis`,
  `canonical_ambient_weight_zero_liveCapacityChart`,
  `ambientZeroChartDatum_liveCapacityChart`,
  `canonical_ambient_weight_zero_capacity_cyclic`,
  `ambientZeroChartDatum_capacity_cyclic`).  At every ambient projective
  world, the full cardinal-capacity configuration of the C-2 gate — the
  coarsest world structure, the constant world family at the algebraic
  Hodge subspace, the vacuous return law, the ternary capacity inequality,
  and the rank-one successor-fold supply — is DERIVED (never assumed) from
  the wave-11 augmentation reading, and the capacity engine
  `originalX_cyclic_of_cardinal_capacity` is fired on it: the first
  honest-world instances where the capacity route produces its
  Krylov-cyclic certificate from a derived configuration.  The
  zero-chart-datum row is fully unconditional (no hypothesis at all); the
  canonical-family row carries exactly the wave-11 instantiation premises.

* **THE DIAGONAL-LETTER CLASSIFICATION**
  (`rank_one_of_successorFold_scalar`, `diagonal_letter_supply_iff_rank_one`,
  `rank_one_of_supply_of_scalar_letters`).  The diagonal letter — the only
  realized correspondence with a green `HodgeCompatible` receipt — supplies
  a chart EXACTLY when the fiber rank is one: at rank ≥ 2 the fold's shift
  action on the basis is not scalar while the diagonal acts as the identity.
  Consequently any supply made only of scalar-operator letters fails at
  every rank ≥ 2 chart: the supply front's remaining content at the
  higher-rank charts is EXACTLY a non-scalar Hodge-compatible realized
  letter.  The frontier is pinned by theorem, not by interpretation.

Every theorem below is a composition of CI-green pieces only; ZERO
placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms.

ROUND-1 CI RECEIPTS (run 48671274171, red): this vintage's `Module.Basis`
is the repr-structure — the anonymous constructor takes the single
`M ≃ₗ[R] (ι →₀ R)` field, so the singleton-basis compiler is rebuilt as an
explicit `LinearEquiv.ofBijective` of the evaluation map `g ↦ (g 0) • v`
(era-scar banked); `emptyWordSeedCertificate` is re-declared in three
further namespaces (`GSTStratificationGate`, `GSTUniversalGenuineClosure`,
`GSTUniversalClosure`) — every reference here is fully qualified to
`GSTWeightZeroUniversalDischarge` (the autoImplicit-poison discipline);
`have`-bound `Fin` literals do not unfold under `rfl`, so the last/first
generator indices are inlined with `show`-reduced dite conditions; the
cross-analytification equalities ride `have`-ascriptions and `Eq.trans`
at default transparency (the wave-11 AUDIT's `rw`-at-implicit-transparency
stall), never `rw` across the family-vs-input spellings.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTClassicalHodgeDiagonalIdentityCorrespondence
open GSTOrbitTrapFirewall
open GSTPersistentHilbertReturn
open GSTCardinalTernaryCapacity
open GSTHilbertFamilyReturn
open GSTCardinalTernaryGeometryReturn
open GSTLiveChartCollapse
open GSTUniversalGenuineClosure
open GSTStratificationGate
open GSTCanonicalGenuineFamily
open GSTClassicalHodgeCodimensionZeroFundamentalCycle
open GSTProjectiveHodgeBigrading
open GSTAmbientWeightZeroAugmentation

namespace GSTAmbientSuccessorFoldSupply

/-! ## §1 The free rank-one supply -/

/-- **THE RANK-ONE FOLD IS THE ZERO OPERATOR.**  At `d = 0` the successor
fold's dite branch is false at the unique index (`0 + 1 < 0 + 1`), so every
summand sends `x` to `ell 0 x • 0 = 0`. -/
theorem successorFold_rank_one_eq_zero {B : Type*} [AddCommGroup B] [Module ℚ B]
    (b : Module.Basis (Fin 1) ℚ B) :
    successorFold 0 b b.coord = 0 := by
  apply LinearMap.ext
  intro x
  rw [successorFold_apply, LinearMap.zero_apply]
  refine Finset.sum_eq_zero ?_
  intro i _
  have hlt : ¬ (i.val + 1 < 0 + 1) := by
    have hi := i.isLt
    omega
  rw [dif_neg hlt, smul_zero]

/-- **THE FREE RANK-ONE SUPPLY.**  The zero fold lies in every
realized-letter span: at a rank-one chart the strict successor-fold supply
holds unconditionally, whatever the letters are.  The first proved
supply-membership theorem of the corpus. -/
theorem successorFold_rank_one_mem_span {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (b : Module.Basis (Fin 1) ℚ (ClassicalHodgeFiber V H p)) :
    successorFold 0 b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2)) := by
  rw [successorFold_rank_one_eq_zero]
  exact Submodule.zero_mem _

/-! ## §2 The singleton-basis compiler (the repr-structure discipline) -/

/-- **A NONZERO GENERATOR COMPILES TO A ONE-VECTOR BASIS.**  The evaluation
map `(g : Fin 1 →₀ ℚ) ↦ (g 0) • v` is bijective (injectivity by the one-hot
escape on `v ≠ 0`; surjectivity by the generator row), and its
`LinearEquiv.ofBijective` inverse is the `repr` field of this vintage's
`Module.Basis` structure. -/
noncomputable def singletonBasis {M : Type*} [AddCommGroup M] [Module ℚ M]
    (v : M) (hne : v ≠ 0) (hgen : ∀ x : M, ∃ r : ℚ, x = r • v) :
    Module.Basis (Fin 1) ℚ M := by
  have hsub : Subsingleton (Fin 1) := by
    refine ⟨fun a b => ?_⟩
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    omega
  have hinj : Function.Injective
      ((Finsupp.lapply (0 : Fin 1)).smulRight v :
        (Fin 1 →₀ ℚ) →ₗ[ℚ] M) := by
    intro g1 g2 h
    simp only [LinearMap.smulRight_apply, Finsupp.lapply_apply] at h
    have h' : ((g1 0 : ℚ) - g2 0) • v = 0 := by
      rw [sub_smul, h, sub_self]
    rcases (smul_eq_zero (R := ℚ)).mp h' with h0 | hv
    · apply Finsupp.ext
      intro i
      have hi : i = 0 := @Subsingleton.elim (Fin 1) hsub i 0
      rw [hi]
      exact sub_eq_zero.mp h0
    · exact absurd hv hne
  have hsurj : Function.Surjective
      ((Finsupp.lapply (0 : Fin 1)).smulRight v :
        (Fin 1 →₀ ℚ) →ₗ[ℚ] M) := by
    intro x
    obtain ⟨r, hr⟩ := hgen x
    refine ⟨Finsupp.single (0 : Fin 1) r, ?_⟩
    have heval : ((Finsupp.lapply (0 : Fin 1)).smulRight v)
        (Finsupp.single (0 : Fin 1) r) = r • v := by
      simp [LinearMap.smulRight_apply, Finsupp.lapply_apply]
    rw [heval]
    exact hr.symm
  exact ⟨(LinearEquiv.ofBijective
    ((Finsupp.lapply (0 : Fin 1)).smulRight v : (Fin 1 →₀ ℚ) →ₗ[ℚ] M)
    ⟨hinj, hsurj⟩).symm⟩

/-! ## §3 The diagonal-letter classification -/

/-- **A SCALAR-CONSTRAINED FOLD FORCES RANK ONE.**  If the successor fold of
a fiber basis is a scalar multiple of the identity, the fiber rank is one:
the fold kills the last basis vector (forcing the scalar to be `0`), then
moves the first basis vector to the second (forcing `b 1 = 0`, contradicting
basis independence). -/
theorem rank_one_of_successorFold_scalar {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (c : ℚ) (hc : successorFold d b b.coord = c • LinearMap.id) :
    d = 0 := by
  by_contra hd0
  have hd1 : 1 ≤ d := by omega
  have hdual : ∀ i j, b.coord i (b j) = if i = j then 1 else 0 := by
    intro i j
    simp [Module.Basis.coord, Finsupp.single_apply, eq_comm]
  have hne : ∀ i : Fin (d + 1), b i ≠ 0 := by
    intro i hi
    have hsum : ∑ j : Fin (d + 1), (if j = i then (1 : ℚ) else 0) • b j = 0 := by
      rw [Finset.sum_eq_single i
        (fun j _ hji => by rw [if_neg hji, zero_smul])
        (fun hcon => absurd (Finset.mem_univ i) hcon),
        if_pos rfl, one_smul]
      exact hi
    have hcoef := (Fintype.linearIndependent_iff (R := ℚ)).mp
      b.linearIndependent (fun j => if j = i then (1 : ℚ) else 0) hsum
    have h1 : ((1 : ℚ)) = 0 := by
      have h2 := hcoef i
      simp at h2
      exact h2
    exact absurd h1 (by norm_num)
  -- the fold kills the last generator
  have hlast : successorFold d b b.coord
      (b ⟨d, Nat.lt_succ_self d⟩) = 0 := by
    rw [successorFold_generator d b b.coord hdual ⟨d, Nat.lt_succ_self d⟩]
    have hcond : ¬ ((⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)).val + 1 < d + 1) := by
      show ¬ (d + 1 < d + 1)
      omega
    rw [dif_neg hcond]
  rw [hc] at hlast
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at hlast
  rcases (smul_eq_zero (R := ℚ)).mp hlast with h | h
  · subst h
    have hcond : ((⟨0, Nat.succ_pos d⟩ : Fin (d + 1)).val + 1 < d + 1) := by
      show 0 + 1 < d + 1
      omega
    have hfirst : successorFold d b b.coord
        (b ⟨0, Nat.succ_pos d⟩) = b ⟨0 + 1, by omega⟩ := by
      rw [successorFold_generator d b b.coord hdual ⟨0, Nat.succ_pos d⟩,
        dif_pos hcond]
    rw [hc, zero_smul, LinearMap.zero_apply] at hfirst
    exact absurd hfirst.symm (hne ⟨1, by omega⟩)
  · exact absurd h (hne ⟨d, Nat.lt_succ_self d⟩)

/-- **THE DIAGONAL LETTER SUPPLIES EXACTLY THE RANK-ONE CHARTS.**  Membership
of the successor fold in the span of the diagonal letter's Hodge operator
holds exactly at `d = 0`: the free rank-one supply for the forward face, and
the shift-not-scalar escape for the reverse face.  The diagonal letter is
the only realized correspondence with a green `HodgeCompatible` receipt, so
this is the exact supply content of everything the corpus can currently
certify about letters. -/
theorem diagonal_letter_supply_iff_rank_one {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p)) :
    (successorFold d b b.coord ∈
      Submodule.span ℚ (Set.range (fun _ : Unit =>
        (diagonalRealized (V := V) (H := H) (p := p)).hodgeOperator
          diagonalRealized_hodgeCompatible))) ↔ d = 0 := by
  constructor
  · intro hmem
    have hrange : Set.range (fun _ : Unit =>
        (diagonalRealized (V := V) (H := H) (p := p)).hodgeOperator
          diagonalRealized_hodgeCompatible)
        = {LinearMap.id} := by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu⟩
        have hu' : (diagonalRealized (V := V) (H := H) (p := p)).hodgeOperator
            diagonalRealized_hodgeCompatible = x := hu
        rw [diagonalRealized_hodgeOperator_eq_id] at hu'
        exact hu'.symm
      · intro hx
        refine ⟨(), ?_⟩
        rw [diagonalRealized_hodgeOperator_eq_id, ← hx]
    rw [hrange] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact rank_one_of_successorFold_scalar b c hc.symm
  · intro hd
    subst hd
    rw [successorFold_rank_one_eq_zero]
    exact Submodule.zero_mem _

/-- **THE SCALAR-ONLY SUPPLY PIN.**  If every Hodge-compatible realized
letter acts as a scalar multiple of the identity, the strict
successor-fold supply can hold only at a rank-one chart: at rank ≥ 2 the
fold's shift action is not scalar, so no span of scalar operators contains
it.  The supply front's remaining content at the higher-rank charts is
EXACTLY a non-scalar Hodge-compatible realized letter. -/
theorem rank_one_of_supply_of_scalar_letters {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat} {d : Nat}
    (b : Module.Basis (Fin (d + 1)) ℚ (ClassicalHodgeFiber V H p))
    (hscalars : ∀ r : {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible},
      ∃ c : ℚ, r.1.hodgeOperator r.2 = c • LinearMap.id)
    (hT : successorFold d b b.coord ∈
      Submodule.span ℚ (Set.range (fun r :
        {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
          r.1.hodgeOperator r.2))) :
    d = 0 := by
  have hle : Submodule.span ℚ (Set.range (fun r :
      {r : RealizedFiniteClosedCorrespondence V H p // r.HodgeCompatible} =>
        r.1.hodgeOperator r.2)) ≤
      Submodule.span ℚ ({LinearMap.id} :
        Set (Module.End ℚ (ClassicalHodgeFiber V H p))) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r, rfl⟩
    obtain ⟨c, hc⟩ := hscalars r
    exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
  have hmem := hle hT
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact rank_one_of_successorFold_scalar b c hc.symm

/-! ## §4 The coarsest-world bundle (generic) -/

/-- **THE RETURN LAW AT THE COARSEST CONSTANT WORLD FAMILY IS VACUOUS.**
A nonempty supporting world set already witnesses membership in `A`: the
negligibility of `{s | x ∈ A}` can only happen when `x ∉ A`, and then the
world set is empty.  Generic in the ambient module. -/
theorem vacuous_return_law_coarsest {M : Type*} [AddCommGroup M] [Module ℚ M]
    (A : Submodule ℚ M) (x : M)
    (hneg : ¬ (emptyWorlds Unit).negligible {s : Unit | x ∈ (fun _ : Unit => A) s}) :
    x ∈ A := by
  by_cases hx : x ∈ A
  · exact hx
  · exfalso
    apply hneg
    change {s : Unit | x ∈ A} = ∅
    ext s
    simp [hx]

/-- **THE RANK-ONE CAPACITY INEQUALITY AT THE COARSEST WORLD.**  At `A = ⊤`
the recurrent-label population at the constant world family contains the
full native ternary residue space of `A`, which has exactly `3 ^ 1`
elements (the radix-3 bridge plus `nativeRadix_card_of_top`), so
`3 ^ 0 < |recurrentLabels|` holds.  Generic in the ambient module; the
wave-12 injection idiom at rank one. -/
theorem coarsest_capacity_of_top {M : Type*} [AddCommGroup M] [Module ℚ M]
    (b : Module.Basis (Fin 1) ℚ M) (A : Submodule ℚ M) (hA : A = ⊤) :
    (3 : ℕ) ^ 0 < Nat.card
      (recurrentLabels (emptyWorlds Unit).negligible b (fun _ : Unit => A)) := by
  have hmem : ∀ v : Fin 1 → ZMod 3,
      v ∈ nativeResidueSpace b A →
      v ∈ recurrentLabels (emptyWorlds Unit).negligible b
          (fun _ : Unit => A) := by
    intro v hv
    change ¬ (emptyWorlds Unit).negligible
      {s : Unit | v ∈ nativeResidueSpace b ((fun _ : Unit => A) s)}
    intro hneg
    change {s : Unit | v ∈ nativeResidueSpace b
        ((fun _ : Unit => A) s)} = ∅ at hneg
    have hm : () ∈ {s : Unit | v ∈ nativeResidueSpace b
        ((fun _ : Unit => A) s)} := by
      show v ∈ nativeResidueSpace b A
      exact hv
    rw [hneg] at hm
    exact absurd hm (by simp)
  let f : nativeResidueSpace b A →
      recurrentLabels (emptyWorlds Unit).negligible b
        (fun _ : Unit => A) :=
    fun v => ⟨v.1, hmem v.1 v.2⟩
  have hf : Function.Injective f := by
    intro a c h
    apply Subtype.ext
    exact congrArg (fun x : recurrentLabels (emptyWorlds Unit).negligible b
        (fun _ : Unit => A) => x.val) h
  have hle := Nat.card_le_card_of_injective f hf
  have htop : Nat.card (nativeResidueSpace b A) = 3 ^ 1 := by
    rw [hA, nativeResidueSpace_eq_radix b (⊤ : Submodule ℚ M)]
    exact GSTCardinalMixedRadixCapacity.nativeRadix_card_of_top 3 b
  calc (3 : ℕ) ^ 0 < 3 ^ 1 :=
        Nat.pow_lt_pow_right (by decide : 1 < (3 : ℕ)) (by omega)
    _ = Nat.card (nativeResidueSpace b A) := htop.symm
    _ ≤ Nat.card (recurrentLabels (emptyWorlds Unit).negligible b
          (fun _ : Unit => A)) := hle

/-! ## §5 The ambient fundamental-class readings -/

/-- **THE AMBIENT FUNDAMENTAL CLASS NONVANISHING, ALONG-TRANSPORTED.**
The cases-defined cast iota-melts at the substituted identification (the
wave-11 kernel-reducible cast discipline), after which the nonvanishing is
the constructed augmentation reading itself. -/
theorem ambientCycleClassZeroAlong_fundamental_ne_zero {n : ℕ}
    {A : AnalytificationData (projectiveWorld n)}
    (hA : A = projectiveWorldAnalytification n) :
    ambientCycleClassZeroAlong hA
      (codimensionZeroFundamentalCycle (projectiveWorld n)) ≠ 0 := by
  subst hA
  exact ambientFundamentalClass_ne_zero n

/-- **THE CANONICAL AMBIENT FUNDAMENTAL CLASS NONVANISHING.**  Any classical
input record whose analytification and weight-zero class map at the ambient
world are the constructed genuine ones has the fundamental component
cycle's class nonzero — the seed-nonvanishing input of the singleton
basis.  The family-vs-input spellings ride `have`-ascriptions and
`Eq.trans` at default transparency (the wave-11 AUDIT discipline). -/
theorem canonical_ambient_weight_zero_class_ne_zero (n : ℕ)
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hcl : inp.cycleClass (projectiveWorld n) 0 = ambientCycleClassZeroAlong hA) :
    (canonicalGenuineFamilyOf inp (projectiveWorld n)).cycleClass 0
      (codimensionZeroFundamentalCycle (projectiveWorld n)) ≠ 0 := by
  intro hzero
  have hzero' : inp.cycleClass (projectiveWorld n) 0
      (codimensionZeroFundamentalCycle (projectiveWorld n)) = 0 := hzero
  have h := congrArg (fun (M : codimensionCycles (projectiveWorld n).X 0 →ₗ[ℚ]
      RationalSingularCohomology (inp.analytification (projectiveWorld n)) (2 * 0)) =>
    M (codimensionZeroFundamentalCycle (projectiveWorld n))) hcl
  exact ambientCycleClassZeroAlong_fundamental_ne_zero hA (h.symm.trans hzero')

/-- **THE CANONICAL AMBIENT SEED NONVANISHING.** -/
theorem canonical_ambient_weight_zero_seed_ne_zero (n : ℕ)
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hcl : inp.cycleClass (projectiveWorld n) 0 = ambientCycleClassZeroAlong hA) :
    (GSTWeightZeroUniversalDischarge.emptyWordSeedCertificate
      (codimensionZeroFundamentalCycle (projectiveWorld n))
      (GSTWeightZeroUniversalDischarge.fundamentalCycle_hodge_zero (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n)))).seed ≠ 0 := by
  intro hzero
  have hseedval : (GSTWeightZeroUniversalDischarge.emptyWordSeedCertificate
      (codimensionZeroFundamentalCycle (projectiveWorld n))
      (GSTWeightZeroUniversalDischarge.fundamentalCycle_hodge_zero (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n)))).seed
      = ⟨(canonicalGenuineFamilyOf inp (projectiveWorld n)).cycleClass 0
          (codimensionZeroFundamentalCycle (projectiveWorld n)),
        GSTWeightZeroUniversalDischarge.fundamentalCycle_hodge_zero (projectiveWorld n)
          (canonicalGenuineFamilyOf inp (projectiveWorld n))⟩ := rfl
  rw [hseedval] at hzero
  have hv := congrArg Subtype.val hzero
  exact canonical_ambient_weight_zero_class_ne_zero n inp hA hcl (by simpa using hv)

/-- **THE AMBIENT WEIGHT-ZERO FIBER BASIS AT THE CANONICAL FAMILY.**  The
empty-word fundamental seed generates the weight-zero fiber (the wave-11
canonical generator row) and is nonzero (this lane's canonical augmentation
nonvanishing), so the singleton-basis compiler produces a one-vector fiber
basis. -/
noncomputable def canonicalAmbientWeightZeroFiberBasis (n : ℕ)
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hcl : inp.cycleClass (projectiveWorld n) 0 = ambientCycleClassZeroAlong hA) :
    Module.Basis (Fin 1) ℚ
      (ClassicalHodgeFiber (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n)) 0) :=
  singletonBasis
    (GSTWeightZeroUniversalDischarge.emptyWordSeedCertificate
      (codimensionZeroFundamentalCycle (projectiveWorld n))
      (GSTWeightZeroUniversalDischarge.fundamentalCycle_hodge_zero (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n)))).seed
    (canonical_ambient_weight_zero_seed_ne_zero n inp hA hcl)
    (canonical_ambient_weight_zero_generator n inp hA hcl)

/-- **THE ZERO-CHART-DATUM FUNDAMENTAL CLASS NONVANISHING.**  Fully
unconditional: the constructed datum's weight-0 class map is the genuine
ambient augmentation by `rfl` (the wave-11 receipt). -/
theorem ambientZeroChartDatum_fundamental_class_ne_zero (n : ℕ) :
    (ambientZeroChartDatum n).cycleClass 0
      (codimensionZeroFundamentalCycle (projectiveWorld n)) ≠ 0 := by
  have h1 : ambientCycleClassZero n
      (codimensionZeroFundamentalCycle (projectiveWorld n)) = 0 → False :=
    ambientFundamentalClass_ne_zero n
  exact h1

/-- **THE ZERO-CHART-DATUM SEED NONVANISHING.** -/
theorem ambientZeroChartDatum_seed_ne_zero (n : ℕ) :
    (GSTWeightZeroUniversalDischarge.emptyWordSeedCertificate
      (codimensionZeroFundamentalCycle (projectiveWorld n))
      (GSTWeightZeroUniversalDischarge.fundamentalCycle_hodge_zero (projectiveWorld n)
        (ambientZeroChartDatum n))).seed ≠ 0 := by
  intro hzero
  have hseedval : (GSTWeightZeroUniversalDischarge.emptyWordSeedCertificate
      (codimensionZeroFundamentalCycle (projectiveWorld n))
      (GSTWeightZeroUniversalDischarge.fundamentalCycle_hodge_zero (projectiveWorld n)
        (ambientZeroChartDatum n))).seed
      = ⟨(ambientZeroChartDatum n).cycleClass 0
          (codimensionZeroFundamentalCycle (projectiveWorld n)),
        GSTWeightZeroUniversalDischarge.fundamentalCycle_hodge_zero (projectiveWorld n)
          (ambientZeroChartDatum n)⟩ := rfl
  rw [hseedval] at hzero
  have hv := congrArg Subtype.val hzero
  exact ambientZeroChartDatum_fundamental_class_ne_zero n (by simpa using hv)

/-- **THE AMBIENT WEIGHT-ZERO FIBER BASIS AT THE CONSTRUCTED ZERO-CHART
DATUM.**  Fully unconditional. -/
noncomputable def ambientZeroChartDatumWeightZeroFiberBasis (n : ℕ) :
    Module.Basis (Fin 1) ℚ
      (ClassicalHodgeFiber (projectiveWorld n) (ambientZeroChartDatum n) 0) :=
  singletonBasis
    (GSTWeightZeroUniversalDischarge.emptyWordSeedCertificate
      (codimensionZeroFundamentalCycle (projectiveWorld n))
      (GSTWeightZeroUniversalDischarge.fundamentalCycle_hodge_zero (projectiveWorld n)
        (ambientZeroChartDatum n))).seed
    (ambientZeroChartDatum_seed_ne_zero n)
    (ambient_fundamental_generator_of_genuine n
      (ambientZeroChartDatum n).analytification
      (ambientZeroChartDatum n).hodgeBigrading
      (ambientZeroChartDatum n).cycleClass rfl rfl)

/-! ## §6 The derived ambient capacity configuration -/

/-- **THE ALGEBRAIC HODGE SUBSPACE AT THE CANONICAL AMBIENT WEIGHT-ZERO
CHART IS EVERYTHING.**  The monogenic row plus the green gate lemma
`seed_mem_algebraicHodgeSubspace`. -/
theorem canonical_ambient_weight_zero_algebraic_eq_top (n : ℕ)
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hcl : inp.cycleClass (projectiveWorld n) 0 = ambientCycleClassZeroAlong hA) :
    AlgebraicHodgeSubspace (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) 0 = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨r, hr⟩ := canonical_ambient_weight_zero_generator n inp hA hcl x
  rw [hr]
  exact Submodule.smul_mem _ r
    (seed_mem_algebraicHodgeSubspace
      (codimensionZeroFundamentalCycle (projectiveWorld n))
      (GSTWeightZeroUniversalDischarge.fundamentalCycle_hodge_zero (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n))))

/-- **THE DERIVED AMBIENT WEIGHT-ZERO CAPACITY CONFIGURATION, CANONICAL
FAMILY.**  At every ambient projective world, for any classical input record
whose analytification and weight-0 class map are the constructed genuine
ones, the full cardinal-capacity configuration of the C-2 gate is DERIVED:
the coarsest world structure, the constant world family at the algebraic
Hodge subspace, the vacuous return law, the ternary capacity inequality
`3 ^ 0 < |recurrentLabels|`, and the free rank-one successor-fold supply.
Never assumed — every condition is discharged from the wave-11 augmentation
reading and the generic coarsest-world bundle. -/
theorem canonical_ambient_weight_zero_liveCapacityChart (n : ℕ)
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hcl : inp.cycleClass (projectiveWorld n) 0 = ambientCycleClassZeroAlong hA) :
    LiveCapacityChart (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) 0 := by
  refine ⟨Unit, emptyWorlds Unit, 0,
    canonicalAmbientWeightZeroFiberBasis n inp hA hcl,
    fun _ : Unit => AlgebraicHodgeSubspace (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) 0,
    fun x hneg => vacuous_return_law_coarsest _ x hneg,
    coarsest_capacity_of_top _ _
      (canonical_ambient_weight_zero_algebraic_eq_top n inp hA hcl),
    successorFold_rank_one_mem_span
      (canonicalAmbientWeightZeroFiberBasis n inp hA hcl)⟩

/-- **THE CAPACITY ENGINE FIRED ON THE DERIVED AMBIENT CONFIGURATION,
CANONICAL FAMILY.**  The green capacity-⇒-sources engine
`originalX_cyclic_of_cardinal_capacity` consumes the derived bundle and
produces the Krylov-cyclic weight-0 certificate at the ambient projective
world — the first honest-world instance of the capacity route with a fully
derived configuration. -/
theorem canonical_ambient_weight_zero_capacity_cyclic (n : ℕ)
    (inp : ClassicalG0Inputs)
    (hA : inp.analytification (projectiveWorld n) = projectiveWorldAnalytification n)
    (hcl : inp.cycleClass (projectiveWorld n) 0 = ambientCycleClassZeroAlong hA) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (projectiveWorld n)
        (canonicalGenuineFamilyOf inp (projectiveWorld n)) 0,
      C.IsKrylovCyclic :=
  originalX_cyclic_of_cardinal_capacity 0 (emptyWorlds Unit)
    (canonicalAmbientWeightZeroFiberBasis n inp hA hcl)
    (fun _ : Unit => AlgebraicHodgeSubspace (projectiveWorld n)
      (canonicalGenuineFamilyOf inp (projectiveWorld n)) 0)
    (fun x hneg => vacuous_return_law_coarsest _ x hneg)
    (coarsest_capacity_of_top _ _
      (canonical_ambient_weight_zero_algebraic_eq_top n inp hA hcl))
    (successorFold_rank_one_mem_span
      (canonicalAmbientWeightZeroFiberBasis n inp hA hcl))

/-- **THE ALGEBRAIC HODGE SUBSPACE AT THE ZERO-CHART DATUM'S WEIGHT-ZERO
CHART IS EVERYTHING.**  Fully unconditional. -/
theorem ambientZeroChartDatum_algebraic_eq_top (n : ℕ) :
    AlgebraicHodgeSubspace (projectiveWorld n) (ambientZeroChartDatum n) 0 = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨r, hr⟩ := ambient_fundamental_generator_of_genuine n
      (ambientZeroChartDatum n).analytification
      (ambientZeroChartDatum n).hodgeBigrading
      (ambientZeroChartDatum n).cycleClass rfl rfl x
  rw [hr]
  exact Submodule.smul_mem _ r
    (seed_mem_algebraicHodgeSubspace
      (codimensionZeroFundamentalCycle (projectiveWorld n))
      (GSTWeightZeroUniversalDischarge.fundamentalCycle_hodge_zero (projectiveWorld n)
        (ambientZeroChartDatum n)))

/-- **THE DERIVED AMBIENT WEIGHT-ZERO CAPACITY CONFIGURATION, ZERO-CHART
DATUM.**  Fully unconditional: the constructed zero-chart datum's weight-0
chart carries the full cardinal-capacity configuration of the C-2 gate at
every ambient projective world, with every condition derived and the free
rank-one supply. -/
theorem ambientZeroChartDatum_liveCapacityChart (n : ℕ) :
    LiveCapacityChart (projectiveWorld n) (ambientZeroChartDatum n) 0 := by
  refine ⟨Unit, emptyWorlds Unit, 0,
    ambientZeroChartDatumWeightZeroFiberBasis n,
    fun _ : Unit => AlgebraicHodgeSubspace (projectiveWorld n)
      (ambientZeroChartDatum n) 0,
    fun x hneg => vacuous_return_law_coarsest _ x hneg,
    coarsest_capacity_of_top _ _
      (ambientZeroChartDatum_algebraic_eq_top n),
    successorFold_rank_one_mem_span
      (ambientZeroChartDatumWeightZeroFiberBasis n)⟩

/-- **THE CAPACITY ENGINE FIRED ON THE DERIVED AMBIENT CONFIGURATION,
ZERO-CHART DATUM.**  Fully unconditional. -/
theorem ambientZeroChartDatum_capacity_cyclic (n : ℕ) :
    ∃ C : RealizedCorrespondenceKrylovCertificate (projectiveWorld n)
        (ambientZeroChartDatum n) 0,
      C.IsKrylovCyclic :=
  originalX_cyclic_of_cardinal_capacity 0 (emptyWorlds Unit)
    (ambientZeroChartDatumWeightZeroFiberBasis n)
    (fun _ : Unit => AlgebraicHodgeSubspace (projectiveWorld n)
      (ambientZeroChartDatum n) 0)
    (fun x hneg => vacuous_return_law_coarsest _ x hneg)
    (coarsest_capacity_of_top _ _
      (ambientZeroChartDatum_algebraic_eq_top n))
    (successorFold_rank_one_mem_span
      (ambientZeroChartDatumWeightZeroFiberBasis n))

/-! ## Receipts (zero placeholder tokens, zero kernel-bridging tactics) -/

#check successorFold_rank_one_eq_zero
#check successorFold_rank_one_mem_span
#check singletonBasis
#check rank_one_of_successorFold_scalar
#check diagonal_letter_supply_iff_rank_one
#check rank_one_of_supply_of_scalar_letters
#check vacuous_return_law_coarsest
#check coarsest_capacity_of_top
#check ambientCycleClassZeroAlong_fundamental_ne_zero
#check canonical_ambient_weight_zero_class_ne_zero
#check canonical_ambient_weight_zero_seed_ne_zero
#check canonicalAmbientWeightZeroFiberBasis
#check ambientZeroChartDatum_fundamental_class_ne_zero
#check ambientZeroChartDatum_seed_ne_zero
#check ambientZeroChartDatumWeightZeroFiberBasis
#check canonical_ambient_weight_zero_algebraic_eq_top
#check canonical_ambient_weight_zero_liveCapacityChart
#check canonical_ambient_weight_zero_capacity_cyclic
#check ambientZeroChartDatum_algebraic_eq_top
#check ambientZeroChartDatum_liveCapacityChart
#check ambientZeroChartDatum_capacity_cyclic
#print axioms successorFold_rank_one_eq_zero
#print axioms successorFold_rank_one_mem_span
#print axioms rank_one_of_successorFold_scalar
#print axioms diagonal_letter_supply_iff_rank_one
#print axioms rank_one_of_supply_of_scalar_letters
#print axioms vacuous_return_law_coarsest
#print axioms coarsest_capacity_of_top
#print axioms ambientCycleClassZeroAlong_fundamental_ne_zero
#print axioms canonical_ambient_weight_zero_class_ne_zero
#print axioms canonical_ambient_weight_zero_seed_ne_zero
#print axioms canonical_ambient_weight_zero_algebraic_eq_top
#print axioms canonical_ambient_weight_zero_liveCapacityChart
#print axioms canonical_ambient_weight_zero_capacity_cyclic
#print axioms ambientZeroChartDatum_algebraic_eq_top
#print axioms ambientZeroChartDatum_liveCapacityChart
#print axioms ambientZeroChartDatum_capacity_cyclic

end GSTAmbientSuccessorFoldSupply

end -- noncomputable section

/-!
MODULE STATUS (Wave 13, lane 13-a — the successor-fold supply front opened,
HYPOTHESIS-FREE assembly of green pieces).  New content: the free rank-one
supply (`successorFold_rank_one_eq_zero`, `successorFold_rank_one_mem_span`
— the first proved supply-membership theorems of the corpus), the
singleton-basis compiler (`singletonBasis`, built on this vintage's
repr-structure via an explicit `LinearEquiv.ofBijective` of the evaluation
map), the diagonal-letter classification (`rank_one_of_successorFold_scalar`,
`diagonal_letter_supply_iff_rank_one`, `rank_one_of_supply_of_scalar_letters`
— the supply front at rank ≥ 2 requires a non-scalar Hodge-compatible
realized letter, by theorem), the generic coarsest-world bundle
(`vacuous_return_law_coarsest`, `coarsest_capacity_of_top`), and the derived
ambient weight-zero capacity configurations with the capacity engine fired
on them (`canonical_ambient_weight_zero_liveCapacityChart`,
`canonical_ambient_weight_zero_capacity_cyclic`,
`ambientZeroChartDatum_liveCapacityChart`,
`ambientZeroChartDatum_capacity_cyclic` — the latter pair fully
unconditional).  ZERO placeholder tokens, ZERO kernel-bridging tactics,
ZERO new axioms; expected axiom set for every `#print axioms` receipt
above: `[propext, Classical.choice, Quot.sound]`.

ROUND-1 CI RECEIPT (run 48671274171, red; all repaired in this round):
the repr-vintage `Module.Basis` constructor (anonymous ⟨equiv⟩, the
`LinearEquiv.ofBijective` rebuild); the four-namespace ambiguity of
`emptyWordSeedCertificate` (all references now fully qualified to
`GSTWeightZeroUniversalDischarge`); the `have`-bound Fin-literal
non-unfolding under `rfl` (inline literals with `show`-reduced dite
conditions); the cross-analytification `rw`-at-implicit-transparency stall
(have-ascriptions + `Eq.trans` at default transparency, per the wave-11
AUDIT discipline); the ill-typed cross-type `Eq` of the Along-transport
lemma (restated as `≠ 0` directly).

REGISTRATION NOTE for the push protocol (WAVE2 §P): registered as a NEW
ROOT of `GSTHodgeProofSpineLib` (append `"GSTAmbientSuccessorFoldSupply"`
to the roots list in lakefile.toml) and the module inventory regenerated
(scripts/gst-proof/import-map.py) in the SAME commit.  The import cone is
the union of the cones of three existing spine roots
(GSTLiveChartCollapse, GSTAmbientWeightZeroAugmentation,
GSTOrbitTrapFirewall); no new module enters any checked lane's closure.
-/
