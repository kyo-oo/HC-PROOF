/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.

# WAVE-23 W2-C — THE INDEPENDENT KRYLOV-CERTIFICATE ROUTE: AUDITED AND REFUTED
AT THE OPERATOR STEP (the owner's forcedWave / D-fold birth / radix engines)

THE QUESTION (W2-C): can the owner's source-production machinery — the cardinal
family (`originalX_sources_of_*`, `strictPermanent_cyclic_of_prime_capacity`),
the D-fold birth (`Program`, `response`, `nativeRun`), the permanent reserve
(`forcedWave`, `wavePrefixSpan`) — realize shift letters `E_{j+1,j}` (or the
whole fold) as Hodge-compatible operators at an arbitrary canonical-family
chart, so that `IsKrylovCyclic` is reached through the radix-capacity gate
instead of the span gate `hT`?

THE VERDICT (this module, every claim Lean-proven below):

* The capacity gate IS the cyclicity gate. `strictPermanent_cyclic_iff_prime_capacity`
  (GSTCardinalTernaryGeometryReturn.lean:317-326) is an IFF; behind it sits
  `native_top_iff_prime_capacity` (GSTCardinalMixedRadixCapacity.lean:216-225)
  `U = ⊤ ↔ q ^ n < card (nativeRadixSpace q b U)` and
  `forcedWave_span_eq_orbit` (GSTPermanentGeometryReserve.lean:777-838).
  The radix route does not weaken the span gate by one drop of content.
* The forced wave is a change of basis of the strict orbit, never an amplifier.
  §1 proves the exact rigidity: if the operator is stable on the seed line,
  every wave vector lies on the seed line and the wave span IS the seed line.
* The radix space of a basis line has exactly `q` labels (§2), so the capacity
  gate `q ^ n < card` fails at every rank `n + 1 ≥ 2` for a line-stable
  certificate (§3). It fires exactly on the monogenic line — the corpus's
  already-landed `emptyWordSeedCertificate` row.
* The word algebra is a weighted SUM algebra (§4): `realizedWordPair` uses only
  `CycleClassOperatorPair.add`/`smul`, never `comp`. Every certificate operator
  lies in the span of its letters' operators; scalar letters (the identity and
  constant graphs — the only letters every chart certifies for free) produce
  scalar certificates, hence line-stable ones (§4).
* The D-fold `Program` carries `nativeFold`/`bettiFold` as FIELDS
  (GSTPersistentDFoldCore.lean:47-48) and `forcedWave` takes `T` as an
  ARGUMENT (GSTPermanentGeometryReserve.lean:770). No owner module turns a
  source into an operator; `originalX_sources_of_prime_capacity` discharges
  the SEED side only.

Zero `sorry`, zero `admit`, zero new axioms, zero `native_decide`.
-/

import GSTCardinalTernaryGeometryReturn
import GSTPersistentHilbertReturn

/-! ## Setup -/

open scoped BigOperators
open AlgebraicGeometry
open GSTProjectiveOverC GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTCardinalTernaryCapacity GSTCardinalMixedRadixCapacity GSTPersistentHilbertReturn
open GSTPermanentGeometryReserve

namespace GSTIndependentKrylovRoute

noncomputable section

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-! ## §1 WAVE RIGIDITY AT A STABLE SEED LINE

The owner's persistent forcing (`forcedWave T z`, GSTPermanentGeometryReserve.lean:770-773)
keeps ONE operator `T` and ONE seed `z` at every step. Its span is the strict
orbit span (`forcedWave_span_eq_orbit`, :777-838). These lemmas pin the
consequence the route must face: a line-stable operator produces a line. -/

/-- Every persistent wave vector of an operator that preserves `U` lies in `U`,
provided the seed does. The two-memory recurrence adds nothing outside. -/
theorem forcedWave_mem_of_mem_stable (T : Module.End ℚ M) (z : M)
    (U : Submodule ℚ M) (hz : z ∈ U) (hT : ∀ x ∈ U, T x ∈ U) :
    ∀ n, GSTPermanentGeometryReserve.forcedWave T z n ∈ U := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simpa [forcedWave] using U.zero_mem
    | 1 => simpa [forcedWave] using hz
    | n+2 =>
      rw [forcedWave]
      exact U.add_mem (U.add_mem (hT _ (ih (n+1) (by omega))) (ih n (by omega))) hz

/-- The plain strict orbit under the same stability. -/
theorem orbit_mem_of_mem_stable (T : Module.End ℚ M) (o : ℕ → M)
    (U : Submodule ℚ M) (h0 : o 0 ∈ U) (hs : ∀ n, o (n+1) = T (o n))
    (hT : ∀ x ∈ U, T x ∈ U) : ∀ n, o n ∈ U := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => rw [hs]; exact hT _ ih

/-- THE RIGIDITY LAW. If the operator preserves the seed line, the entire
persistent wave spans exactly the seed line. The forced wave cannot leave
the line, so no radix label off the line can ever appear in its span. -/
theorem forcedWave_span_eq_span_singleton_of_stable (T : Module.End ℚ M) (z : M)
    (hT : ∀ x ∈ Submodule.span ℚ ({z} : Set M), T x ∈ Submodule.span ℚ ({z} : Set M)) :
    Submodule.span ℚ (Set.range (GSTPermanentGeometryReserve.forcedWave T z))
      = Submodule.span ℚ ({z} : Set M) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact forcedWave_mem_of_mem_stable T z _ (Submodule.subset_span (Set.mem_singleton z)) hT n
  · apply Submodule.span_le.mpr
    rintro x (rfl : x = z)
    exact Submodule.subset_span ⟨1, by simp [forcedWave]⟩

/-- The zero operator (the operator of the empty word and of every constant
graph at positive weight) is line-stable on every seed. -/
theorem seedLine_stable_zero (z : M) :
    ∀ x ∈ Submodule.span ℚ ({z} : Set M),
      (0 : Module.End ℚ M) x ∈ Submodule.span ℚ ({z} : Set M) := by
  intro x _
  simp

/-- Every scalar operator (the operator of the identity graph and of its
rational multiples) is line-stable on every seed. -/
theorem seedLine_stable_smul_id (c : ℚ) (z : M) :
    ∀ x ∈ Submodule.span ℚ ({z} : Set M),
      (c • LinearMap.id : Module.End ℚ M) x ∈ Submodule.span ℚ ({z} : Set M) := by
  intro x hx
  have h : (c • LinearMap.id : Module.End ℚ M) x = c • x := by simp
  rw [h]
  exact Submodule.smul_mem _ _ hx

/-! ## §2 THE RADIX SPACE OF A BASIS LINE HAS EXACTLY `q` LABELS -/

/-- The `ZMod q`-subspace of address vectors supported at the zero address only. -/
def zeroTail (q n : ℕ) : Submodule (ZMod q) (Fin (n+1) → ZMod q) where
  carrier := {v | ∀ i, i ≠ 0 → v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [Pi.add_apply, ha i hi, hb i hi]
  zero_mem' := by
    intro i hi
    rfl
  smul_mem' := by
    intro c a ha i hi
    simp [Pi.smul_apply, smul_eq_mul, ha i hi]

/-- The zero-address embedding of `ZMod q` into the address space. -/
def zeroTailEmbed (q n : ℕ) (c : ZMod q) : Fin (n+1) → ZMod q :=
  fun i => if i = 0 then c else 0

theorem zeroTailEmbed_mem (q n : ℕ) (c : ZMod q) : zeroTailEmbed q n c ∈ zeroTail q n := by
  intro i hi
  simp [zeroTailEmbed, hi]

/-- It is a one-address space: bijection onto `ZMod q` through the zero coordinate. -/
def zeroTailEquiv (q n : ℕ) : zeroTail q n ≃ ZMod q where
  toFun v := v.1 0
  invFun c := ⟨zeroTailEmbed q n c, zeroTailEmbed_mem q n c⟩
  left_inv := by
    intro v
    apply Subtype.ext
    funext i
    show zeroTailEmbed q n (v.1 0) i = v.1 i
    by_cases hi : i = 0
    · subst hi
      simp [zeroTailEmbed]
    · have hv : (v : Fin (n+1) → ZMod q) i = 0 := v.2 i hi
      simp [zeroTailEmbed, hi, hv]
  right_inv := by
    intro c
    show zeroTailEmbed q n c 0 = c
    simp [zeroTailEmbed]

theorem card_zeroTail (q n : ℕ) [NeZero q] : Nat.card (zeroTail q n) = q := by
  rw [Nat.card_congr (zeroTailEquiv q n), Nat.card_eq_fintype_card, ZMod.card]

/-- The corpus duality receipt (GSTCardinalTernaryGeometryReturn.lean:89-91), isolated. -/
theorem basis_coord_dual (b : Module.Basis (Fin (n+1)) ℚ M) (i j : Fin (n+1)) :
    b.coord i (b j) = if i = j then 1 else 0 := by
  simp [Module.Basis.coord, Finsupp.single_apply, eq_comm]

/-- The owner's integer packet reads off exactly its integer coordinate. -/
theorem basis_coord_packet (b : Module.Basis (Fin (n+1)) ℚ M)
    (i : Fin (n+1)) (a : Fin (n+1) → ℤ) :
    b.coord i (integerPacket b a) = (a i : ℚ) := by
  simp only [integerPacket, map_sum, map_smul]
  rw [Finset.sum_eq_single i]
  · rw [basis_coord_dual b, if_pos rfl, smul_eq_mul, mul_one]
  · intro j _ hij
    rw [basis_coord_dual b, if_neg (Ne.symm hij), smul_eq_mul, mul_zero]
  · simp

/-- An integer packet on the basis line `span {b 0}` has zero off-line coordinates. -/
theorem mem_span_singleton_basis_zero (b : Module.Basis (Fin (n+1)) ℚ M)
    (a : Fin (n+1) → ℤ)
    (ha : integerPacket b a ∈ Submodule.span ℚ ({b 0} : Set M))
    (i : Fin (n+1)) (hi : i ≠ 0) : a i = 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ha
  have h0 : b.coord i (c • b 0) = (0 : ℚ) := by
    rw [map_smul, basis_coord_dual b, if_neg hi, smul_zero]
  have h1 : b.coord i (integerPacket b a) = (a i : ℚ) := basis_coord_packet b i a
  rw [hc] at h0
  rw [h1] at h0
  exact Int.cast_eq_zero.mp h0

/-- THE LINE'S RADIX SPACE. At the basis line `span ℚ {b 0}`, the owner's
`nativeRadixSpace` is EXACTLY the zero-tail space: a label is realizable
by an integer packet on the line iff it vanishes off the zero address. -/
theorem nativeRadixSpace_basis_zero (q : ℕ) [NeZero q]
    (b : Module.Basis (Fin (n+1)) ℚ M) :
    nativeRadixSpace q b (Submodule.span ℚ ({b 0} : Set M)) = zeroTail q n := by
  apply Submodule.ext
  intro v
  constructor
  · rintro ⟨a, ha, rfl⟩
    intro i hi
    have hzero : a i = 0 := mem_span_singleton_basis_zero b a ha i hi
    simp [radix, hzero]
  · intro hv
    refine ⟨fun i => if i = 0 then ((v 0).val : ℤ) else 0, ?_, ?_⟩
    · have hpa : integerPacket b (fun i => if i = 0 then ((v 0).val : ℤ) else 0)
          = ((v 0).val : ℚ) • b 0 := by
        simp only [integerPacket]
        rw [Finset.sum_eq_single (0 : Fin (n+1))]
        · rw [if_pos rfl]; simp
        · intro i _ hi
          rw [if_neg hi, Int.cast_zero, zero_smul]
        · simp
      rw [hpa]
      exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    · funext i
      by_cases hi : i = 0
      · subst hi
        simp [radix, ZMod.natCast_val]
      · simp [radix, hv i hi, if_neg hi]

/-- EXACT COUNT. The line carries `q` radix labels — never `q ^ n + 1` for `n ≥ 1`. -/
theorem card_nativeRadixSpace_basis_zero (q : ℕ) [NeZero q]
    (b : Module.Basis (Fin (n+1)) ℚ M) :
    Nat.card (nativeRadixSpace q b (Submodule.span ℚ ({b 0} : Set M))) = q := by
  rw [nativeRadixSpace_basis_zero q b, card_zeroTail]

/-! ## §3 THE CAPACITY GATE AT A LINE-STABLE CERTIFICATE -/

section Certificate

variable {V : SmoothProjectiveComplexScheme} {H : HodgeBigradedBettiData V} {p : ℕ}

/-- The Hodge orbit of a certificate whose operator preserves a submodule. -/
theorem hodgeOrbit_mem_of_stable (C : RealizedCorrespondenceKrylovCertificate V H p)
    (U : Submodule ℚ (ClassicalHodgeFiber V H p)) (h0 : C.hodgeOrbit 0 ∈ U)
    (hT : ∀ x ∈ U, C.hodgeOperator x ∈ U) : ∀ n, C.hodgeOrbit n ∈ U :=
  orbit_mem_of_mem_stable C.hodgeOperator C.hodgeOrbit U h0 (fun _ => rfl) hT

/-- A LINE-STABLE CERTIFICATE IS NEVER CYCLIC OFF THE MONOGENIC LINE.
If the operator preserves the seed line and the seed is a basis vector of a
basis with at least two vectors, the orbit span is the seed line and misses
the second basis vector. -/
theorem not_cyclic_of_stable_seed_line (C : RealizedCorrespondenceKrylovCertificate V H p)
    (n : ℕ) (hn : 1 ≤ n)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (hseed : C.seed = b 0)
    (hT : ∀ x ∈ Submodule.span ℚ ({C.seed} : Set (ClassicalHodgeFiber V H p)),
      C.hodgeOperator x ∈ Submodule.span ℚ ({C.seed} : Set (ClassicalHodgeFiber V H p))) :
    ¬ C.IsKrylovCyclic := by
  intro hcyc
  change Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤ at hcyc
  have hspan : Submodule.span ℚ (Set.range C.hodgeOrbit)
      ≤ Submodule.span ℚ ({C.seed} : Set (ClassicalHodgeFiber V H p)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact hodgeOrbit_mem_of_stable C _ (Submodule.subset_span (Set.mem_singleton C.seed)) hT k
  have hline : Submodule.span ℚ ({C.seed} : Set (ClassicalHodgeFiber V H p))
      = Submodule.span ℚ ({b 0} : Set (ClassicalHodgeFiber V H p)) := by
    rw [hseed]
  obtain ⟨i₁, hi₁⟩ : ∃ i : Fin (n+1), i ≠ 0 := by
    refine ⟨⟨1, by omega⟩, ?_⟩
    intro heq
    have hval := congrArg Fin.val heq
    exact absurd hval (by simp [Fin.val_mk, Fin.val_zero])
  have h1 : b i₁ ∈ Submodule.span ℚ ({b 0} : Set (ClassicalHodgeFiber V H p)) := by
    have hmem : b i₁ ∈ Submodule.span ℚ (Set.range C.hodgeOrbit) := by
      rw [hcyc]
      trivial
    rw [← hline]
    exact hspan hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
  have e0 : b.coord i₁ (b i₁) = (1 : ℚ) := by
    rw [basis_coord_dual b, if_pos rfl]
  have e1 : b.coord i₁ (c • b 0) = (0 : ℚ) := by
    rw [map_smul, basis_coord_dual b, if_neg hi₁, smul_zero]
  rw [hc] at e1
  exact absurd (e0.symm.trans e1) one_ne_zero

/-- THE CAPACITY GATE FAILS OFF THE LINE. The exact hypothesis shape of
`strictPermanent_cyclic_of_prime_capacity` (GSTCardinalTernaryGeometryReturn.lean:296-312)
is refuted at every rank `≥ 2` for a line-stable certificate with a basis seed. -/
theorem capacity_gate_fails_of_stable_seed_line
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (q : ℕ) [Fact (Nat.Prime q)] (n : ℕ) (hn : 1 ≤ n)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (hseed : C.seed = b 0)
    (hT : ∀ x ∈ Submodule.span ℚ ({C.seed} : Set (ClassicalHodgeFiber V H p)),
      C.hodgeOperator x ∈ Submodule.span ℚ ({C.seed} : Set (ClassicalHodgeFiber V H p))) :
    ¬ q ^ n < Nat.card (nativeRadixSpace q b
      (Submodule.span ℚ (Set.range
        (GSTPermanentGeometryReserve.forcedWave C.hodgeOperator C.seed)))) := by
  have hline : Submodule.span ℚ (Set.range (GSTPermanentGeometryReserve.forcedWave
        C.hodgeOperator C.seed))
      = Submodule.span ℚ ({b 0} : Set (ClassicalHodgeFiber V H p)) := by
    refine (forcedWave_span_eq_span_singleton_of_stable C.hodgeOperator C.seed hT).trans ?_
    rw [hseed]
  rw [hline, card_nativeRadixSpace_basis_zero q b]
  have hq : 1 ≤ q := (Fact.out : Nat.Prime q).pos
  have hpow : q ≤ q ^ n := by
    have h := Nat.pow_le_pow_right hq hn
    rwa [pow_one] at h
  omega

/-- SHARPNESS. For a line-stable certificate with a basis seed, cyclicity
holds exactly at rank one — the monogenic chart already closed by
`exists_cyclic_certificate_of_monogenic_chart` (GSTUniversalGenuineClosure.lean:159). -/
theorem isKrylovCyclic_iff_rank_one_of_stable_seed_line
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (n : ℕ) (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (hseed : C.seed = b 0)
    (hT : ∀ x ∈ Submodule.span ℚ ({C.seed} : Set (ClassicalHodgeFiber V H p)),
      C.hodgeOperator x ∈ Submodule.span ℚ ({C.seed} : Set (ClassicalHodgeFiber V H p))) :
    C.IsKrylovCyclic ↔ n = 0 := by
  constructor
  · intro hcyc
    by_contra hn0
    exact not_cyclic_of_stable_seed_line C n (by omega) b hseed hT hcyc
  · rintro rfl
    haveI hsub : Subsingleton (Fin (0+1)) :=
      ⟨fun a c => Fin.ext (by have := a.2; have := c.2; omega)⟩
    have hb : ∀ i : Fin (0+1), b i = b 0 := fun i => congrArg b (Subsingleton.elim i 0)
    have hr : Set.range b = ({b 0} : Set (ClassicalHodgeFiber V H p)) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        rw [hb i]
        exact Set.mem_singleton _
      · intro hx
        exact ⟨0, (Set.mem_singleton_iff.mp hx).symm⟩
    have htop : Submodule.span ℚ ({b 0} : Set (ClassicalHodgeFiber V H p)) = ⊤ := by
      rw [← hr]
      exact b.span_eq
    show Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤
    apply top_unique
    rw [← htop, ← hseed]
    apply Submodule.span_le.mpr
    rintro x hx
    have hxs : x = C.seed := Set.mem_singleton_iff.mp hx
    subst hxs
    exact Submodule.subset_span ⟨0, rfl⟩

/-- The gate fires exactly on the monogenic line (`n = 0`): the line's `q`
labels exceed `q ^ 0 = 1` for every prime. This is the capacity form of the
monogenic row — nothing beyond it. -/
theorem capacity_gate_fires_at_rank_one
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (q : ℕ) [Fact (Nat.Prime q)]
    (b : Module.Basis (Fin (0+1)) ℚ (ClassicalHodgeFiber V H p))
    (hseed : C.seed = b 0)
    (hT : ∀ x ∈ Submodule.span ℚ ({C.seed} : Set (ClassicalHodgeFiber V H p)),
      C.hodgeOperator x ∈ Submodule.span ℚ ({C.seed} : Set (ClassicalHodgeFiber V H p))) :
    q ^ 0 < Nat.card (nativeRadixSpace q b
      (Submodule.span ℚ (Set.range
        (GSTPermanentGeometryReserve.forcedWave C.hodgeOperator C.seed)))) := by
  have hline : Submodule.span ℚ (Set.range (GSTPermanentGeometryReserve.forcedWave
        C.hodgeOperator C.seed))
      = Submodule.span ℚ ({b 0} : Set (ClassicalHodgeFiber V H p)) := by
    refine (forcedWave_span_eq_span_singleton_of_stable C.hodgeOperator C.seed hT).trans ?_
    rw [hseed]
  rw [hline, card_nativeRadixSpace_basis_zero q b]
  simpa using (Fact.out : Nat.Prime q).one_lt

/-! ## §4 THE WORD ALGEBRA IS A SPAN ALGEBRA -/

/-- Every operator of a realized word lies in ANY submodule that contains the
operators of its letters. `realizedWordPair` (GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:256-262)
is a weighted sum; the certificate's operator is therefore confined to the
span of its letters. -/
theorem realizedWordPair_cohomology_mem_of_letters
    (W : RealizedCorrespondenceWord V H p)
    (U : Submodule ℚ (RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
      RationalSingularCohomology H.analytification (2 * p)))
    (hU : ∀ a ∈ W, (a.2.cohomologyOperator : RationalSingularCohomology H.analytification
        (2 * p) →ₗ[ℚ] RationalSingularCohomology H.analytification (2 * p)) ∈ U) :
    (realizedWordPair W).cohomologyOperator ∈ U := by
  induction W with
  | nil =>
    simp only [realizedWordPair, CycleClassOperatorPair.zero]
    exact U.zero_mem
  | cons a W ih =>
    obtain ⟨q, R⟩ := a
    simp only [List.mem_cons] at hU
    simp only [realizedWordPair, CycleClassOperatorPair.add, CycleClassOperatorPair.smul,
      RealizedFiniteClosedCorrespondence.operatorPair_cohomology]
    exact U.add_mem (U.smul_mem q (hU _ (Or.inl rfl))) (ih (fun c hc => hU c (Or.inr hc)))

/-- The certificate's Hodge operator is the word operator read on the fiber. -/
theorem certificate_hodgeOperator_apply (C : RealizedCorrespondenceKrylovCertificate V H p)
    (x : ClassicalHodgeFiber V H p) :
    (C.hodgeOperator x).1 = (realizedWordPair C.word).cohomologyOperator x.1 :=
  rfl

/-- SCALAR LETTERS GIVE SCALAR WORDS. If every letter of the word acts as a
rational scalar multiple of the identity, so does the word. -/
theorem realizedWordPair_cohomology_eq_smul_id_of_scalar_letters
    (W : RealizedCorrespondenceWord V H p)
    (hscalar : ∀ a ∈ W, ∃ c : ℚ,
      (a.2.cohomologyOperator : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
        RationalSingularCohomology H.analytification (2 * p)) = c • LinearMap.id) :
    ∃ c : ℚ, (realizedWordPair W).cohomologyOperator = c • LinearMap.id := by
  induction W with
  | nil => exact ⟨0, by simp [realizedWordPair, CycleClassOperatorPair.zero]⟩
  | cons a W ih =>
    obtain ⟨q, R⟩ := a
    simp only [List.mem_cons] at hscalar
    obtain ⟨d, hd⟩ := hscalar _ (Or.inl rfl)
    obtain ⟨c, hc⟩ := ih (fun e he => hscalar e (Or.inr he))
    refine ⟨q * d + c, ?_⟩
    -- W27-R9 residue: `hd`, obtained from `hscalar _ (Or.inl rfl)`, keeps the
    -- letter operator in the `(q, R).2.cohomologyOperator` pair-projection
    -- spelling, so a `simp only [hd, …]` consumption never fires (the f10a30f CI
    -- round flagged `hd` as an unused simp argument) and the `rw` tail dies on
    -- the unreduced `R.cohomologyOperator`.  Canonicalize the letter operator by
    -- iota, pin the cons fold of `realizedWordPair` with the corpus's `rfl`-`have`
    -- idiom (GSTWeightZeroVandermondeDischarge.lean:86-89; the fold is
    -- definitionally transparent through `CycleClassOperatorPair.add`/`.smul` and
    -- the `rfl`-proven `operatorPair_cohomology`), then consume literally.
    have hR : R.cohomologyOperator = d • LinearMap.id := hd
    have hword : (realizedWordPair ((q, R) :: W)).cohomologyOperator
        = q • R.cohomologyOperator + (realizedWordPair W).cohomologyOperator := rfl
    rw [hword, hc, hR, smul_smul, add_smul]

/-- SCALAR LETTERS GIVE LINE-STABLE CERTIFICATES. -/
theorem certificate_hodgeOperator_eq_smul_id_of_scalar_letters
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (hscalar : ∀ a ∈ C.word, ∃ c : ℚ,
      (a.2.cohomologyOperator : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
        RationalSingularCohomology H.analytification (2 * p)) = c • LinearMap.id) :
    ∃ c : ℚ, ∀ x : ClassicalHodgeFiber V H p, C.hodgeOperator x = c • x := by
  obtain ⟨c, hc⟩ := realizedWordPair_cohomology_eq_smul_id_of_scalar_letters C.word hscalar
  refine ⟨c, fun x => ?_⟩
  apply Subtype.ext
  show (realizedWordPair C.word).cohomologyOperator x.1 = (c • x).1
  rw [hc]
  simp

/-- THE UNIVERSALLY CERTIFIED LETTERS CANNOT REACH CYCLICITY OFF THE LINE.
The identity graph (`graphRealized G 𝟙`, operator `id`) and the constant graphs
(operator `0` at positive weight) are the only letters every chart certifies
for free (GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra.lean:162-173).
Every word in scalar letters yields a line-stable certificate. -/
theorem not_cyclic_of_scalar_letters
    (C : RealizedCorrespondenceKrylovCertificate V H p)
    (hscalar : ∀ a ∈ C.word, ∃ c : ℚ,
      (a.2.cohomologyOperator : RationalSingularCohomology H.analytification (2 * p) →ₗ[ℚ]
        RationalSingularCohomology H.analytification (2 * p)) = c • LinearMap.id)
    (n : ℕ) (hn : 1 ≤ n)
    (b : Module.Basis (Fin (n+1)) ℚ (ClassicalHodgeFiber V H p))
    (hseed : C.seed = b 0) : ¬ C.IsKrylovCyclic := by
  obtain ⟨c, hc⟩ := certificate_hodgeOperator_eq_smul_id_of_scalar_letters C hscalar
  apply not_cyclic_of_stable_seed_line C n hn b hseed
  intro x hx
  rw [hc x]
  exact Submodule.smul_mem _ _ hx

end Certificate

#print axioms forcedWave_mem_of_mem_stable
#print axioms orbit_mem_of_mem_stable
#print axioms forcedWave_span_eq_span_singleton_of_stable
#print axioms seedLine_stable_zero
#print axioms seedLine_stable_smul_id
#print axioms card_zeroTail
#print axioms zeroTailEmbed_mem
#print axioms basis_coord_dual
#print axioms basis_coord_packet
#print axioms mem_span_singleton_basis_zero
#print axioms nativeRadixSpace_basis_zero
#print axioms card_nativeRadixSpace_basis_zero
#print axioms hodgeOrbit_mem_of_stable
#print axioms not_cyclic_of_stable_seed_line
#print axioms capacity_gate_fails_of_stable_seed_line
#print axioms isKrylovCyclic_iff_rank_one_of_stable_seed_line
#print axioms capacity_gate_fires_at_rank_one
#print axioms realizedWordPair_cohomology_mem_of_letters
#print axioms certificate_hodgeOperator_apply
#print axioms realizedWordPair_cohomology_eq_smul_id_of_scalar_letters
#print axioms certificate_hodgeOperator_eq_smul_id_of_scalar_letters
#print axioms not_cyclic_of_scalar_letters

end -- noncomputable section

end GSTIndependentKrylovRoute
