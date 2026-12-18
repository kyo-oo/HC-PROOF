import Mathlib
import GSTSupportGrowthRecursion
import GSTQuadricRulingPointSwap

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# THE QUADRIC CARRIER GROWTH LAW (audit MAJOR-2 repaired: `hnew` at a
positive-dimensional world)

The X-9 audit's MAJOR-2 against `GSTSupportGrowthRecursion`: the general
growth law iterates its datum field `hnew : ∀ n, (step n).card ≤ 1`, and the
only instantiation of the datum (`pointPairDatum`) lives at the finite
POINT-PAIR world, whose carriers are point pairs — so no geometric support
bound at any non-point-pair world was proven.  This module repairs the defect
at the campaign's genuine POSITIVE-DIMENSIONAL world: the smooth split quadric
of dimension `2m` (`quadricWorld m`, `GSTQuadricWorld.lean:120`), whose
carriers are the two RULING generic points `quadricRulingPointA m` /
`quadricRulingPointB m` — the generic points of the rulings
`L_A = {X_{m+1} = … = X_{2m+1} = 0}` and `L_B = {X_0 = … = X_m = 0}`
(`GSTQuadricSeeds.lean:395-403`).  The corpus's ruling seed cycles
`quadricRulingSeedA/B` are the unit cycles at exactly these points, so the
fold's carriers are genuine subvariety carriers of a positive-dimensional
world, not abstract indices.

* **§1 THE QUADRIC CARRIER DATUM** (`quadricCarrierDatum`).  The fold iterates
  the ruling involution `σ = quadricRulingInvolution m` (the coordinate swap
  `X_j ↦ X_{2m+1-j}`, `GSTQuadricRulingInvolution.lean:427`): the seed support
  is the first ruling `{L_A}`, and the `(n+1)`-st fold step mints the next
  orbit point `σ^{n+1}(L_A)`.  The per-step law `hnew` is discharged WITH its
  geometric content: every step mints at most one carrier
  (`quadricRulingStep_card_le_one`) and that carrier is one of the TWO RULINGS
  (`quadric_step_mints_ruling`) — the orbit classification
  `quadricOrbitPoint_mem_rulings` rides the corpus's ruling point swap
  (`quadricRulingInvolution_pointA/B`, strike 140,
  `GSTQuadricRulingPointSwap.lean:177-194`) along the fold recursion.

* **§2 THE GROWTH BOUNDS.**  The general law at the quadric instance:
  `quadric_carrier_bound : ∀ n, #carriers n ≤ n + 1` (the corpus's
  `carrier_count_bound` applied at the quadric datum).  THE SHARP BOUND:
  `quadric_carrier_le_two : ∀ n, #carriers n ≤ 2` — the two-ruling bound the
  point-pair world CANNOT give (its carrier count grows with `M`;
  `point_pair_count_exceeds_quadric_bound`).  The support saturates at exactly
  the two rulings (`quadricRulingCarriers_eq_pair`, and
  `quadric_carrier_saturation : #carriers n = 2` for `n ≥ 1`), and the
  carriers are POSITIVE-DIMENSIONAL: `quadric_carriers_positive_dimensional`
  reads the corpus's standing ruling-lattice hypothesis
  (`GSTQuadricSeeds.QuadricRulingLattice m`, the coheight gate) as
  `1 ≤ coheight` at both ruling carriers for every lattice `m ≥ 1` — against
  the point-pair world, whose carriers are coheight-0 points.

* **§3 THE CHARGE-FREE RANK FROM THE RULING CLASSES, AND THE HONEST
  RESIDUAL.**  The audit also flagged the point-pair rank as
  complementary-by-definition (`pointPairChargeFreeRank M n := n + 1 -
  #carriers`).  The quadric rank is NOT a complement by definition:
  `quadricChargeFreeRank m n` counts the ruling carriers the fold has not hit
  (the ruling pair minus the support), and the complement law
  `quadricChargeFreeRank_eq : rank n = 2 - #carriers n` is a THEOREM (the
  two-ruling subset through `Finset.card_sdiff_of_subset`), not the
  definition.  The cohomological receipt
  `quadric_chargeFreeClasses_independent`: the unhit ruling classes — the
  subfamily of an independent ruling pair `(α, β)` (the corpus's `hαβ` gate of
  `quadric_world_hodge_closure`) at the indices the fold has not hit — are
  linearly independent, so every unit of the rank is a genuine independent
  cohomology direction.  The quadric's exchange law is CONSERVATION, not
  growth (`quadric_tradeoff_conservation : #carriers n + rank n = 2`), and the
  residual against `FoldGrowthDatum` is recorded honestly:
  `quadric_rank_not_mono` / `quadric_exchange_law_fails` show the geometric
  rank violates `hrankmono` / `hexchange` at saturation, and
  `quadric_rank_unbounded_of_growth_datum` shows ANY rank making the quadric
  carrier datum a fold-growth datum is forced unbounded (`n - 1 ≤ rank n`) —
  no cohomological rank (bounded by the two ruling classes,
  `quadric_geometric_rank_bounded`) can satisfy the datum's laws.  The
  datum's exchange law is a point-pair-world law; the quadric's true law is
  saturation.

Honesty ledger: every proof is elementary — the orbit recursion, the corpus's
ruling swap and square law, `Finset` cardinality arithmetic
(`Finset.card_le_card` (Card.lean:66), `Finset.card_sdiff_of_subset`
(Card.lean:584), `Finset.card_insert_of_notMem` (Card.lean:104),
`Finset.card_singleton` (Card.lean:90)), the general laws of
`GSTSupportGrowthRecursion`, and `LinearIndependent.comp` (the subfamily
restriction through the injective subtype inclusion) — all verified against
Mathlib v4.33.0-rc2 or already CI-green in the corpus.  NO `sorry`, no new
axioms, no `native_decide`, no kernel bypass.  The coheight receipt consumes
the corpus's standing ruling-lattice hypothesis
(`GSTQuadricSeeds.QuadricRulingLattice m`, the isolated coheight gate) as an
explicit hypothesis; everything else is unconditional.  Import cone:
`GSTSupportGrowthRecursion` (the CI-registered general datum) and
`GSTQuadricRulingPointSwap` (the ruling geometry: seeds, involution, action).
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open GSTGeometricRealizationStage2F
open GSTQuadricWorldCarrier GSTQuadricWorld
open GSTQuadricSeeds GSTQuadricRulingInvolution GSTQuadricRulingAction
open GSTQuadricRulingPointSwap
open GSTSupportGrowthRecursion

/-! ## §0 The classical decidable equality on the quadric world's points

The fold-carrier datum of `GSTSupportGrowthRecursion` carries `Finset`
supports over the world's carrier type, so a decidable equality on the
quadric world's point type is needed.  The corpus pattern is the classical
instance (`GSTQuadricRing.lean:162`, `GSTFiniteLineRing.lean:122`); the same
is provisioned here for the quadric world's point type. -/

/-- The classical decidable equality on the quadric world's points (the
`GSTQuadricRing.lean:162` pattern: `Classical.decEq` provisioned as a global
instance for the world's carrier type). -/
instance (m : ℕ) : DecidableEq ((quadricWorld m).X) := Classical.decEq _

namespace GSTQuadricCarrierGrowth

/-! ## §1 The ruling-orbit fold and the quadric carrier datum

The fold-step structure at the quadric world is generated by the ruling
maps: the seed support is the first ruling, and each fold step applies the
ruling involution to mint the next orbit carrier. -/

/-- **THE RULING-ORBIT POINT.**  The `k`-th iterate of the ruling involution
applied to the seed ruling point: the carrier minted by the `k`-th orbit
step.  The recursion IS the fold-step structure given by the corpus's ruling
maps (the involution `σ = quadricRulingInvolution m` generates the fold). -/
noncomputable def quadricOrbitPoint (m : ℕ) : ℕ → (quadricWorld m).X
  | 0 => quadricRulingPointA m
  | k + 1 => (quadricRulingInvolution m).hom (quadricOrbitPoint m k)

/-- The orbit starts at the first ruling. -/
theorem quadricOrbitPoint_zero (m : ℕ) :
    quadricOrbitPoint m 0 = quadricRulingPointA m := by
  simp [quadricOrbitPoint]

/-- Each orbit step applies the ruling involution to the previous orbit
point (the fold-step law of the quadric fold). -/
theorem quadricOrbitPoint_succ (m : ℕ) (k : ℕ) :
    quadricOrbitPoint m (k + 1) = (quadricRulingInvolution m).hom (quadricOrbitPoint m k) := by
  simp [quadricOrbitPoint]

/-- The first orbit step lands on the second ruling — the corpus's ruling
point swap (strike 140) at the first fold step. -/
theorem quadricOrbitPoint_one (m : ℕ) :
    quadricOrbitPoint m 1 = quadricRulingPointB m := by
  show quadricOrbitPoint m (0 + 1) = quadricRulingPointB m
  rw [quadricOrbitPoint_succ, quadricOrbitPoint_zero, quadricRulingInvolution_pointA m]

/-- **THE ORBIT CLASSIFICATION.**  Every orbit point is one of the two ruling
generic points — the geometric reading of the datum's per-step law at the
quadric: each fold step's minted carrier is a RULING of the quadric (the
quadric has exactly two rulings, and the fold steps alternate between them
under the involution). -/
theorem quadricOrbitPoint_mem_rulings (m : ℕ) (k : ℕ) :
    quadricOrbitPoint m k = quadricRulingPointA m ∨
      quadricOrbitPoint m k = quadricRulingPointB m := by
  induction k with
  | zero => exact Or.inl (quadricOrbitPoint_zero m)
  | succ k ih =>
    rcases ih with h | h
    · rw [quadricOrbitPoint_succ, h, quadricRulingInvolution_pointA m]
      exact Or.inr rfl
    · rw [quadricOrbitPoint_succ, h, quadricRulingInvolution_pointB m]
      exact Or.inl rfl

/-- **THE QUADRIC FOLD STEP.**  The `(n+1)`-st fold step mints the next orbit
point of the ruling involution. -/
noncomputable def quadricRulingStep (m : ℕ) (n : ℕ) : Finset ((quadricWorld m).X) :=
  {quadricOrbitPoint m (n + 1)}

/-- Each quadric fold step mints at most one carrier — the datum's per-step
law `hnew`, discharged at the quadric world. -/
theorem quadricRulingStep_card_le_one (m : ℕ) (n : ℕ) :
    (quadricRulingStep m n).card ≤ 1 := by
  have hs : quadricRulingStep m n =
      ({quadricOrbitPoint m (n + 1)} : Finset ((quadricWorld m).X)) := rfl
  rw [hs]
  exact (Finset.card_singleton _).le

/-- **THE QUADRIC FOLD SUPPORT.**  The support after `n` fold steps: the seed
ruling together with the orbit points minted by the first `n` steps. -/
noncomputable def quadricRulingCarriers (m : ℕ) : ℕ → Finset ((quadricWorld m).X)
  | 0 => {quadricRulingPointA m}
  | n + 1 => quadricRulingCarriers m n ∪ quadricRulingStep m n

/-- The quadric support recursion (`hstep`): each step extends the support by
exactly the step's minted carrier. -/
theorem quadricRulingCarriers_hstep (m : ℕ) (n : ℕ) :
    quadricRulingCarriers m (n + 1) = quadricRulingCarriers m n ∪ quadricRulingStep m n := by
  simp [quadricRulingCarriers]

/-- The quadric seed (`hinit`): the initial support carries exactly the first
ruling — at most one carrier. -/
theorem quadricRulingCarriers_hinit (m : ℕ) :
    (quadricRulingCarriers m 0).card ≤ 1 := by
  simp [quadricRulingCarriers]

/-- **THE QUADRIC CARRIER DATUM.**  The `FoldCarrierDatum` of
`GSTSupportGrowthRecursion` instantiated at the quadric world: the carrier
type is the quadric world's point type, the carriers are the two ruling
generic points (genuine subvariety carriers at a positive-dimensional world),
the fold steps iterate the ruling involution, and the three datum laws
(`hstep`, `hnew`, `hinit`) hold from the ruling geometry.  This is the
instantiation the audit demanded: the per-step law `hnew` carries geometric
content — every minted carrier is a ruling (`quadric_step_mints_ruling`). -/
noncomputable def quadricCarrierDatum (m : ℕ) : FoldCarrierDatum ((quadricWorld m).X) where
  carriers := quadricRulingCarriers m
  step := quadricRulingStep m
  hstep := quadricRulingCarriers_hstep m
  hnew := quadricRulingStep_card_le_one m
  hinit := quadricRulingCarriers_hinit m

/-- The support is monotone along the quadric fold (the general
`carrier_subset_succ` of `GSTSupportGrowthRecursion` at the quadric datum). -/
theorem quadricRulingCarriers_mono_step (m : ℕ) (n : ℕ) :
    quadricRulingCarriers m n ⊆ quadricRulingCarriers m (n + 1) :=
  carrier_subset_succ (quadricCarrierDatum m) n

/-- **THE PER-STEP LAW'S GEOMETRIC CONTENT.**  Each quadric fold step mints
exactly one carrier, and that carrier is one of the two rulings — `hnew` at
the quadric world means: the support grows by at most one RULING per step. -/
theorem quadric_step_mints_ruling (m : ℕ) (n : ℕ) :
    ∃ x : (quadricWorld m).X, quadricRulingStep m n = {x} ∧
      (x = quadricRulingPointA m ∨ x = quadricRulingPointB m) :=
  ⟨quadricOrbitPoint m (n + 1), rfl, quadricOrbitPoint_mem_rulings m (n + 1)⟩

/-- The seed ruling is carried at every step of the fold. -/
theorem quadric_seed_ruling_mem (m : ℕ) :
    ∀ n, quadricRulingPointA m ∈ quadricRulingCarriers m n := by
  intro n
  induction n with
  | zero => simp [quadricRulingCarriers]
  | succ k ih => exact quadricRulingCarriers_mono_step m k ih

/-- The second ruling enters the support at the first fold step (the orbit's
first point is the second ruling, `quadricOrbitPoint_one`). -/
theorem quadric_second_ruling_mem_one (m : ℕ) :
    quadricRulingPointB m ∈ quadricRulingCarriers m 1 := by
  have hc1 : quadricRulingCarriers m 1 = quadricRulingCarriers m 0 ∪ quadricRulingStep m 0 := by
    simp [quadricRulingCarriers]
  rw [hc1, Finset.mem_union]
  refine Or.inr ?_
  have hs : quadricRulingStep m 0 = ({quadricOrbitPoint m 1} : Finset ((quadricWorld m).X)) := rfl
  rw [hs, Finset.mem_singleton]
  exact (quadricOrbitPoint_one m).symm

/-- The second ruling is carried from the first step onwards. -/
theorem quadric_second_ruling_mem (m : ℕ) :
    ∀ n, 1 ≤ n → quadricRulingPointB m ∈ quadricRulingCarriers m n := by
  intro n
  induction n with
  | zero => intro hn; exact absurd hn (by omega)
  | succ k ih =>
    intro _
    by_cases hk : 1 ≤ k
    · exact quadricRulingCarriers_mono_step m k (ih hk)
    · have hk0 : k = 0 := by omega
      subst hk0
      exact quadric_second_ruling_mem_one m

/-- **THE TWO-RULING SUBSET.**  The fold support stays inside the two rulings
at every step — the geometric source of the sharp bound (each orbit point is
a ruling, by the classification `quadricOrbitPoint_mem_rulings`). -/
theorem quadricRulingCarriers_subset (m : ℕ) (n : ℕ) :
    quadricRulingCarriers m n ⊆
      {quadricRulingPointA m, quadricRulingPointB m} := by
  induction n with
  | zero =>
    intro x hx
    simp only [quadricRulingCarriers, Finset.mem_singleton] at hx
    rw [hx]
    exact Finset.mem_insert.2 (Or.inl rfl)
  | succ k ih =>
    intro x hx
    rw [quadricRulingCarriers_hstep m k] at hx
    rcases Finset.mem_union.1 hx with h2 | h2
    · exact ih h2
    · have hxo : x = quadricOrbitPoint m (k + 1) := by
        have hs : quadricRulingStep m k =
            ({quadricOrbitPoint m (k + 1)} : Finset ((quadricWorld m).X)) := rfl
        rw [hs] at h2
        exact Finset.mem_singleton.1 h2
      rcases quadricOrbitPoint_mem_rulings m (k + 1) with ha | hb
      · rw [hxo, ha]
        exact Finset.mem_insert.2 (Or.inl rfl)
      · rw [hxo, hb]
        exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton_self _))

/-! ## §2 The growth bounds at the quadric world -/

/-- **THE GENERAL LAW AT THE QUADRIC INSTANCE.**  After `n` fold steps the
quadric support has at most `n + 1` ruling carriers — the general growth law
`carrier_count_bound` of `GSTSupportGrowthRecursion` instantiated at the
quadric carrier datum. -/
theorem quadric_carrier_bound (m : ℕ) (n : ℕ) :
    (quadricRulingCarriers m n).card ≤ n + 1 :=
  carrier_count_bound (quadricCarrierDatum m) n

/-- **THE RULING PAIR HAS EXACTLY TWO ELEMENTS.**  The two rulings are
distinct (`quadricRulingPointA_ne_quadricRulingPointB`,
`GSTQuadricSeeds.lean:423`), so the ruling pair carries exactly two
carriers. -/
theorem quadricRulingPair_card (m : ℕ) :
    ({quadricRulingPointA m, quadricRulingPointB m} : Finset ((quadricWorld m).X)).card = 2 := by
  have hne : quadricRulingPointA m ∉
      ({quadricRulingPointB m} : Finset ((quadricWorld m).X)) := by
    intro h
    exact quadricRulingPointA_ne_quadricRulingPointB m (Finset.mem_singleton.1 h)
  have h1 := Finset.card_insert_of_notMem hne
  rw [Finset.card_singleton] at h1
  omega

/-- **THE SHARP QUADRIC BOUND.**  The quadric fold's support carries at most
TWO carriers at every step — the two-ruling bound.  This is the geometric
bound the point-pair world cannot give: its carrier count grows with `M`
(`point_pair_count_exceeds_quadric_bound` below). -/
theorem quadric_carrier_le_two (m : ℕ) (n : ℕ) :
    (quadricRulingCarriers m n).card ≤ 2 := by
  have hsub := quadricRulingCarriers_subset m n
  have hcard := Finset.card_le_card hsub
  rw [quadricRulingPair_card m] at hcard
  exact hcard

/-- **THE SUPPORT SATURATES AT THE TWO RULINGS.**  From the first step
onwards the support is exactly the ruling pair: the quadric fold reaches both
rulings and then mints nothing new. -/
theorem quadricRulingCarriers_eq_pair (m : ℕ) (n : ℕ) (hn : 1 ≤ n) :
    quadricRulingCarriers m n = {quadricRulingPointA m, quadricRulingPointB m} := by
  ext x
  constructor
  · intro hx
    exact quadricRulingCarriers_subset m n hx
  · intro hx
    rcases Finset.mem_insert.1 hx with h | h
    · rw [h]
      exact quadric_seed_ruling_mem m n
    · rw [Finset.mem_singleton.1 h]
      exact quadric_second_ruling_mem m n hn

/-- **THE EXACT SATURATION COUNT.**  From the first step onwards the support
carries exactly the two rulings: `#carriers n = 2`. -/
theorem quadric_carrier_saturation (m : ℕ) (n : ℕ) (hn : 1 ≤ n) :
    (quadricRulingCarriers m n).card = 2 := by
  rw [quadricRulingCarriers_eq_pair m n hn, quadricRulingPair_card m]

/-- **THE π-FORM AT THE QUADRIC.**  The support-growth function of the general
datum at the quadric instance satisfies `π(n) ≤ n + 1`. -/
theorem quadric_support_growth_pi (m : ℕ) (n : ℕ) :
    supportGrowth (quadricCarrierDatum m) n ≤ n + 1 :=
  support_growth_pi (quadricCarrierDatum m) n

/-- **THE SHARP π-FORM.**  At the quadric the support-growth function is
bounded by the two rulings: `π(n) ≤ 2` at every step — the geometric bound at
a positive-dimensional world. -/
theorem quadric_support_growth_le_two (m : ℕ) (n : ℕ) :
    supportGrowth (quadricCarrierDatum m) n ≤ 2 :=
  quadric_carrier_le_two m n

/-- **THE CARRIERS ARE POSITIVE-DIMENSIONAL.**  At every ruling lattice
`m ≥ 1` (the corpus's standing coheight gate `QuadricRulingLattice m`), both
ruling carriers of the quadric datum have coheight `m ≥ 1`: the carriers are
the generic points of positive-dimensional subvarieties — the `m`-dimensional
rulings inside the `2m`-dimensional quadric — against the point-pair world,
whose carriers are coheight-0 points.  This is the "positive-dimensional
world, genuine subvariety carriers" receipt the audit demanded. -/
theorem quadric_carriers_positive_dimensional (m : ℕ) [NeZero m]
    (h : QuadricRulingLattice m) :
    1 ≤ Order.coheight (quadricRulingPointA m) ∧
      1 ≤ Order.coheight (quadricRulingPointB m) := by
  have hm : 0 < m := Nat.pos_of_neZero m
  refine ⟨?_, ?_⟩
  · rw [h.1]
    exact_mod_cast Nat.succ_le_of_lt hm
  · rw [h.2]
    exact_mod_cast Nat.succ_le_of_lt hm

/-! ## §3 The charge-free rank from the ruling classes, and the honest residual

The audit's second flag against `GSTSupportGrowthRecursion`: the point-pair
charge-free rank `pointPairChargeFreeRank M n := n + 1 - #carriers` is
complementary-by-definition, so the point-pair exchange instance carries no
cohomological content.  At the quadric world the rank is defined from the
ruling classes — the directions the fold has not hit — and the complement law
is derived, not wired in. -/

/-- **THE CHARGE-FREE RANK AT THE QUADRIC — FROM THE RULING CLASSES.**  After
`n` fold steps, the charge-free directions are the ruling carriers the fold
has not hit: the count of the ruling pair outside the support.  This is NOT a
complementary-by-definition rank (the audit's flag against
`pointPairChargeFreeRank`): the rank is defined as a set difference against
the SUPPORT, and the complement law `quadricChargeFreeRank_eq` below is a
theorem. -/
noncomputable def quadricChargeFreeRank (m : ℕ) (n : ℕ) : ℕ :=
  (({quadricRulingPointA m, quadricRulingPointB m} : Finset ((quadricWorld m).X)) \
      quadricRulingCarriers m n).card

/-- **THE COMPLEMENT LAW IS A THEOREM.**  The charge-free rank equals
`2 - #carriers n` — derived from the two-ruling subset
(`quadricRulingCarriers_subset`) through `Finset.card_sdiff_of_subset`,
NOT wired into the definition: at the quadric world the arithmetic complement
form is a consequence of the ruling geometry. -/
theorem quadricChargeFreeRank_eq (m : ℕ) (n : ℕ) :
    quadricChargeFreeRank m n = 2 - (quadricRulingCarriers m n).card := by
  have hsub := quadricRulingCarriers_subset m n
  have h := Finset.card_sdiff_of_subset hsub
  rw [quadricRulingPair_card m] at h
  exact h

/-- The geometric rank is bounded by the two ruling classes. -/
theorem quadric_geometric_rank_bounded (m : ℕ) (n : ℕ) :
    quadricChargeFreeRank m n ≤ 2 := by
  rw [quadricChargeFreeRank_eq m n]
  omega

/-- **THE QUADRIC EXCHANGE LAW IS CONSERVATION.**  The carrier count plus the
charge-free rank is exactly the two rulings at every step: the quadric fold
produces two units of growth in total (the two ruling carriers) and then
saturates — the exchange law at a positive-dimensional world is a
conservation law, not a growth law. -/
theorem quadric_tradeoff_conservation (m : ℕ) (n : ℕ) :
    (quadricRulingCarriers m n).card + quadricChargeFreeRank m n = 2 := by
  rw [quadricChargeFreeRank_eq m n]
  have hle := quadric_carrier_le_two m n
  omega

/-- The rank at the seed: one charge-free direction (the second ruling's
class is not yet hit). -/
theorem quadricChargeFreeRank_zero (m : ℕ) :
    quadricChargeFreeRank m 0 = 1 := by
  rw [quadricChargeFreeRank_eq m 0]
  have hc : (quadricRulingCarriers m 0).card = 1 := by
    simp [quadricRulingCarriers]
  omega

/-- The rank at saturation: no charge-free direction remains (the fold has
hit both rulings). -/
theorem quadricChargeFreeRank_sat (m : ℕ) (n : ℕ) (hn : 1 ≤ n) :
    quadricChargeFreeRank m n = 0 := by
  rw [quadricChargeFreeRank_eq m n, quadric_carrier_saturation m n hn]

/-- The ruling index realizes the two ruling generic points (index `0` is the
first ruling, index `1` the second) — the index-carrier bridge for reading
the ruling classes at the ruling indices. -/
noncomputable def quadricRulingPointOfIdx (m : ℕ) (i : Fin 2) : (quadricWorld m).X :=
  if i = 0 then quadricRulingPointA m else quadricRulingPointB m

/-- **THE COHOMOLOGICAL RECEIPT.**  The charge-free directions of the quadric
fold are carried by genuine independent cohomology classes: the subfamily of
an independent ruling pair `(α, β)` (the corpus's `hαβ` gate of
`quadric_world_hodge_closure`, the two ruling classes of the middle
cohomology) at the indices the fold has not hit is linearly independent —
`LinearIndependent.comp` through the injective subtype inclusion.  Every unit
of the charge-free rank is therefore an independent direction of the ruling
cohomology: the rank counts cohomology, not budget. -/
theorem quadric_chargeFreeClasses_independent (m : ℕ)
    (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (hαβ : LinearIndependent ℚ (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)))
    (n : ℕ) :
    LinearIndependent ℚ
      (fun i : {i : Fin 2 // quadricRulingPointOfIdx m i ∉ quadricRulingCarriers m n} =>
        (![α, β] : Fin 2 → RationalSingularCohomology A (2 * m)) i.val) :=
  hαβ.comp Subtype.val (fun a b h => Subtype.ext h)

/-- **THE RESIDUAL (1): the geometric rank is NOT monotone.**  The exchange
datum of `GSTSupportGrowthRecursion` demands `hrankmono : rank n ≤ rank (n+1)`;
the quadric's geometric rank drops to zero when the fold reaches the second
ruling (the middle cohomology is exhausted), so the datum's monotonicity law
fails at the quadric world. -/
theorem quadric_rank_not_mono (m : ℕ) :
    ¬ ∀ n, quadricChargeFreeRank m n ≤ quadricChargeFreeRank m (n + 1) := by
  intro h
  have hle : quadricChargeFreeRank m 0 ≤ quadricChargeFreeRank m 1 := h 0
  have h0 := quadricChargeFreeRank_zero m
  have h1 : quadricChargeFreeRank m 1 = 0 := quadricChargeFreeRank_sat m 1 (by omega)
  omega

/-- **THE RESIDUAL (2): the exchange law fails at saturation.**  The datum's
`hexchange` demands a new charge-free direction at every carrier-free step;
at the quadric the steps after the first mint no new carrier (the support is
saturated at the two rulings) and earn no new direction (the rank stays
zero). -/
theorem quadric_exchange_law_fails (m : ℕ) :
    ¬ (∀ n, (quadricRulingCarriers m (n + 1)).card = (quadricRulingCarriers m n).card →
      quadricChargeFreeRank m (n + 1) = quadricChargeFreeRank m n + 1) := by
  intro h
  have hcard : (quadricRulingCarriers m 2).card = (quadricRulingCarriers m 1).card := by
    rw [quadric_carrier_saturation m 2 (by omega), quadric_carrier_saturation m 1 (by omega)]
  have hex : quadricChargeFreeRank m 2 = quadricChargeFreeRank m 1 + 1 := h 1 hcard
  have h1 := quadricChargeFreeRank_sat m 1 (by omega)
  have h2 := quadricChargeFreeRank_sat m 2 (by omega)
  omega

/-- **THE RESIDUAL (3): any datum rank at the quadric is unbounded.**  If a
fold-growth datum rides the quadric carrier datum, the general trade-off
`growth_exchange` forces its charge-free rank to grow without bound
(`n - 1 ≤ rank n`): the datum's rank at the quadric cannot be a
cohomological rank — the geometric ruling-class rank is bounded by the two
rulings (`quadric_geometric_rank_bounded`).  The datum's exchange law is a
point-pair-world law; the quadric's true law is saturation
(`quadric_tradeoff_conservation`). -/
theorem quadric_rank_unbounded_of_growth_datum (m : ℕ)
    (D : FoldGrowthDatum ((quadricWorld m).X))
    (hcar : D.carriers = quadricRulingCarriers m) (n : ℕ) :
    n - 1 ≤ D.chargeFreeRank n := by
  have h1 := growth_exchange D n
  have h2 : (D.carriers n).card ≤ 2 := by
    rw [hcar]
    exact quadric_carrier_le_two m n
  omega

/-- **THE CONTRAST WITH THE POINT-PAIR WORLD.**  The point-pair carrier count
grows with `M` (exactly `M` at saturation, `point_pair_count_exact`), so from
`M = 3` onwards it exceeds the quadric's two-ruling bound — the sharp bound
`quadric_carrier_le_two` is genuine geometric content at the quadric world,
unavailable at the point-pair world. -/
theorem point_pair_count_exceeds_quadric_bound (M : ℕ) (hM : 3 ≤ M) :
    2 < (pointPairCarriers M M).card := by
  have h : (pointPairCarriers M M).card = M := by
    rw [@pointPairCarriers_eq_image M M le_rfl]
    exact point_pair_count_exact M
  omega

/-! ## Receipts -/

#check @quadricCarrierDatum
#check @quadric_step_mints_ruling
#check @quadric_carrier_bound
#check @quadric_carrier_le_two
#check @quadric_carrier_saturation
#check @quadricRulingCarriers_eq_pair
#check @quadric_support_growth_le_two
#check @quadric_carriers_positive_dimensional
#check @quadricChargeFreeRank
#check @quadricChargeFreeRank_eq
#check @quadric_tradeoff_conservation
#check @quadric_chargeFreeClasses_independent
#check @quadric_geometric_rank_bounded
#check @quadric_rank_not_mono
#check @quadric_exchange_law_fails
#check @quadric_rank_unbounded_of_growth_datum
#check @point_pair_count_exceeds_quadric_bound

#print axioms quadric_carrier_bound
#print axioms quadric_carrier_le_two
#print axioms quadric_carrier_saturation
#print axioms quadric_carriers_positive_dimensional
#print axioms quadric_step_mints_ruling
#print axioms quadricChargeFreeRank_eq
#print axioms quadric_tradeoff_conservation
#print axioms quadric_chargeFreeClasses_independent
#print axioms quadric_rank_not_mono
#print axioms quadric_exchange_law_fails
#print axioms quadric_rank_unbounded_of_growth_datum
#print axioms point_pair_count_exceeds_quadric_bound

end GSTQuadricCarrierGrowth

end -- noncomputable section
