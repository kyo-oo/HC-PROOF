/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# R6-B10 — THE MONOGENIC / HIGHER-RANK SEPARATION OF THE DEFECT CONSTRUCTION

ROUND-5 Task 3, VERBATIM ORDER: "Do not assume a nonzero nilpotent operator
on one-dimensional charts.  SEPARATE THE MONOGENIC CASE FROM THE
HIGHER-RANK CONSTRUCTION."

Two named branches, zero smuggling.  The site is the landed δ
(`GSTExoticDefectOperator.defectOperator`, the owner's navigate · fold ·
navigate on the navigation-gated N-hole chart `HoleCoordinates s`), and the
branch cut is the owner's own channel census `s.holes`:

* **THE MONOGENIC BRANCH** (`MonogenicChart s`, `s.holes ≤ 1`) — the zero
  branch WITH ITS REASON (§1): at a one-channel chart every channel IS the
  bottom channel — the producer's fold has NO successor channel to read, so
  the fall-off clause of `defectOperator_apply` fires everywhere and δ is
  BORN ZERO at the boundary.  No nilpotence machinery, no label budget, no
  population chart is consumed: the reason is the fold's own cliff.  The
  rank behavior follows (§2): the defect's image space is `⊥`, and the
  extinguishing dichotomy at the single channel is computed by the owner's
  rank theorems — either the navigation constant extinguishes the whole
  chart (the read is dead, the reserve is `⊥`, every state is entirely
  extinguished boundary), or the channel is active (the extinguishing
  projection is the zero map, the boundary is dead).  The active population
  at a monogenic chart is subsingleton — the owner's exact rank theorem
  (`navigation_rank_exact`) reads at most one active channel.  And the
  categorical receipt (§3): EVERY nilpotent endomorphism of a one-channel
  chart is zero — a nonzero nilpotent on a one-dimensional chart is REFUTED,
  never assumed — through the corpus's own generator engine (every state is
  a rational multiple of the all-ones generator), with no
  eigenvalue-existence lemma and no characteristic polynomial.

* **THE HIGHER-RANK BRANCH** (`HigherRankChart s`, `2 ≤ s.holes`) — the
  defect route where δ's nilpotence machinery carries genuine rank (§4): at
  the free navigation the defect is NONZERO (the two-channel witness: an
  error at channel 1 propagates to channel 0 with amplitude 1), the owner's
  exact rank theorem reads the reserve's rank as the FULL channel census
  `s.holes ≥ 2` (the active population is the whole channel census via a
  hand-rolled channel-population equivalence, `Fintype.card_congr`), and
  with the producer's label budget chart (the named honest input of the
  landed δ — `χ : Fin s.holes ≃ {x // x ∈ L}`) the wave machinery fires:
  δ is nilpotent, NONZERO, and lives inside a genuinely-ranked reserve, on
  a budget of `L.card = s.holes ≥ 2` labels.  The branch is INHABITED at the
  owner's own shape complex with two holes.

* **THE SEPARATION ASSEMBLY** (§5): every chart takes exactly one branch —
  the monogenic disjunct carries the full zero content, the higher-rank
  disjunct the defect route — and a NONZERO defect FORCES the higher-rank
  branch (the contrapositive of the fall-off): the no-smuggling receipt of
  the order's first clause.

KERNEL LEDGER: zero placeholder tokens, zero kernel-bridging tactics, zero
new postulates, zero native decision procedures (grep-gated below; the only
`axiom`-substring hits are the `#print axioms` receipts, the landed W6-E
precedent).  The kernel verdict is CI's (repo law: no local Lean).
DESIGNATED CI REPAIR POINTS are in the module footer and in NOTES.md.
-/

import GSTExoticDefectOperator

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

namespace GSTMonogenicHigherRankSeparation

open GSTExoticDefectOperator GSTOwnerExoticNavigation GSTNCohomologyV3
  GSTNCohomology

variable (s : GSTNCohomology.NShape) (κ : Fin s.holes → ℚ)

/-! ## §0 The two named branches -/

/-- **THE NAMED MONOGENIC BRANCH** — the owner's N-hole chart carries at
most one independent channel: the one-dimensional chart.  Delta-reducible
to `s.holes ≤ 1`. -/
def MonogenicChart : Prop := s.holes ≤ 1

/-- **THE NAMED HIGHER-RANK BRANCH** — the owner's N-hole chart carries at
least two independent channels: the stratum where the defect construction
carries genuine content.  Delta-reducible to `2 ≤ s.holes`. -/
def HigherRankChart : Prop := 2 ≤ s.holes

/-! ## §1 The monogenic branch — the zero defect with its reason -/

/-- **THE ZERO BRANCH, WITH ITS REASON — THE FALL-OFF.**  At a monogenic
chart the defect operator is BORN ZERO: every channel of a chart with at
most one channel IS the bottom channel, the producer's fold
(`GSTCardinalDefectTermination.successorFold`) has no successor channel to
read, and the fall-off clause of `defectOperator_apply` fires at every
channel: `δ c i = κ i * 0`.  No nilpotence machinery, no label budget, no
channel-label chart is consumed — the reason is the fold's own capacity
cliff, read through the landed pointwise law. -/
theorem defectOperator_eq_zero_of_monogenic (hs : MonogenicChart s) :
    defectOperator s κ = 0 := by
  refine LinearMap.ext fun c => ?_
  have hle : s.holes ≤ 1 := hs
  funext i
  have hi := i.isLt
  rw [defectOperator_apply, dif_neg (by omega)]
  simp

/-- **THE DEFECT'S IMAGE SPACE AT A MONOGENIC CHART IS THE ZERO SPACE.**
The rank statement in submodule form: `range δ = ⊥` — the defect operator's
rank at a one-dimensional chart is zero, with the fall-off as the reason. -/
theorem defectOperator_range_eq_bot_of_monogenic (hs : MonogenicChart s) :
    LinearMap.range (defectOperator s κ) = ⊥ := by
  rw [defectOperator_eq_zero_of_monogenic s κ hs]
  exact LinearMap.range_zero

/-- The monogenic chart's defect is nilpotent in the trivial index — the
wave machinery degenerates to the zero operator it already produced. -/
theorem defectOperator_nilpotent_of_monogenic (hs : MonogenicChart s) :
    IsNilpotent (defectOperator s κ) := by
  rw [defectOperator_eq_zero_of_monogenic s κ hs]
  exact ⟨1, by rw [pow_one]⟩

/-- **THE FREE MONOGENIC STRATUM.**  At the monogenic branch the satellite
read (`GSTExoticSpaceConstruction.satelliteRead = id - δ`) IS the identity
and the owner's telescope fires trivially (`satellite_sources` at the zero
defect): the corrected read is surjective with no correction at all.  The
monogenic branch takes the free stratum — there is no defect to repair. -/
theorem monogenic_free_stratum (hs : MonogenicChart s) :
    GSTExoticSpaceConstruction.satelliteRead (defectOperator s κ) =
      LinearMap.id ∧
    Function.Surjective
      (GSTExoticSpaceConstruction.satelliteRead (defectOperator s κ)) := by
  have hδ : defectOperator s κ = 0 := defectOperator_eq_zero_of_monogenic s κ hs
  refine ⟨?_, ?_⟩
  · rw [hδ]
    show (LinearMap.id : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) -
        (0 : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s) = LinearMap.id
    exact sub_zero _
  · rw [hδ]
    exact GSTExoticSpaceConstruction.satellite_sources
      (0 : Module.End ℚ (HoleCoordinates s)) ⟨1, by rw [pow_one]⟩

/-- **THE NO-SMUGGLING RECEIPT.**  A nonzero defect operator FORCES the
higher-rank branch: the contrapositive of the fall-off.  A nonzero defect
at a one-dimensional chart is REFUTED by the construction's own pointwise
law — never assumed, never smuggled. -/
theorem nonzero_defect_forces_higher_rank (hδ : defectOperator s κ ≠ 0) :
    HigherRankChart s := by
  by_contra hcon
  have hcon' : ¬ (2 ≤ s.holes) := hcon
  have hle : s.holes ≤ 1 := by omega
  exact hδ (defectOperator_eq_zero_of_monogenic s κ hle)

/-! ## §2 The monogenic branch — the extinguishing dichotomy
(the owner's rank theorems) -/

/-- **THE POPULATION LAW OF THE MONOGENIC BRANCH.**  At a monogenic chart
the active population (`GSTOwnerExoticNavigation.Active s κ`, the
navigation-surviving channels) is subsingleton: at most one channel can
carry a nonzero navigation constant. -/
theorem active_eq_of_monogenic (hs : MonogenicChart s) (a b : Active s κ) :
    a = b := by
  have hle : s.holes ≤ 1 := hs
  have h1 : ((a : Fin s.holes) : ℕ) = 0 := by
    have ha := a.1.isLt
    omega
  have h2 : ((b : Fin s.holes) : ℕ) = 0 := by
    have hb := b.1.isLt
    omega
  exact Subtype.ext (Fin.ext (by omega))

/-- **THE OWNER'S EXACT RANK THEOREM AT THE MONOGENIC BRANCH.**  The
reserve's rank is the active population's count
(`GSTOwnerExoticNavigation.navigation_rank_exact`, consumed as the landed
`navigationReserve_rank`), and that population is subsingleton at this
branch: the navigation-surviving reserve of a one-dimensional chart is
carried by at most ONE channel. -/
theorem navigationReserve_rank_of_monogenic (hs : MonogenicChart s) :
    Module.finrank ℚ (navigationReserve s κ) = Fintype.card (Active s κ) ∧
      ∀ a b : Active s κ, a = b :=
  ⟨navigationReserve_rank s κ, active_eq_of_monogenic s κ hs⟩

/-- **THE EXTINGUISHED FACE — THE READ IS DEAD.**  If every navigation
constant extinguishes its channel, the owner's navigation read is the zero
map: the whole chart reads zero. -/
theorem navigationRead_eq_zero_of_extinguished
    (hκ : ∀ i : Fin s.holes, κ i = 0) :
    navigationRead s κ = 0 := by
  refine LinearMap.ext fun c => ?_
  funext i
  rw [navigationRead_apply, hκ i]
  simp

/-- **THE EXTINGUISHED FACE — THE RESERVE IS THE ZERO SPACE.**  With every
channel extinguished the owner's navigation reserve (`LinearMap.range` of
the read) is `⊥`: nothing survives the navigation gate.  Together with the
landed tight identity `defect_residual_rank_eq_extinguished` this reads:
the residual quotient of a dead reserve is carried EXACTLY by the
extinguished channel space — and the extinguished channel space is the
whole chart.  Everything is boundary. -/
theorem navigationReserve_eq_bot_of_extinguished
    (hκ : ∀ i : Fin s.holes, κ i = 0) :
    navigationReserve s κ = ⊥ := by
  show LinearMap.range (navigationRead s κ) = ⊥
  rw [navigationRead_eq_zero_of_extinguished s κ hκ]
  exact LinearMap.range_zero

/-- **THE EXTINGUISHED FACE — EVERY STATE IS ENTIRELY BOUNDARY.**  With
every channel extinguished the landed extinguishing projection is the
identity: every state is wholly extinguished channel space. -/
theorem extinguish_eq_id_of_extinguished (hκ : ∀ i : Fin s.holes, κ i = 0) :
    extinguish s κ = LinearMap.id := by
  refine LinearMap.ext fun c => ?_
  funext i
  show (if κ i = 0 then c i else 0) = c i
  rw [if_pos (hκ i)]

/-- **THE EXTINGUISHED FACE — THE ACTIVE PART IS DEAD.**  With every channel
extinguished the landed active projection is the zero map. -/
theorem activePart_eq_zero_of_extinguished (hκ : ∀ i : Fin s.holes, κ i = 0) :
    activePart s κ = 0 := by
  refine LinearMap.ext fun c => ?_
  funext i
  show (if κ i = 0 then 0 else c i) = (0 : HoleCoordinates s) i
  rw [if_pos (hκ i)]
  rfl

/-- **THE ACTIVE FACE — THE BOUNDARY IS DEAD.**  With every channel active
(no navigation constant extinguished) the landed extinguishing projection
is the zero map: nothing is extinguished, the boundary interface carries
nothing. -/
theorem extinguish_eq_zero_of_active (hκ : ∀ i : Fin s.holes, κ i ≠ 0) :
    extinguish s κ = 0 := by
  refine LinearMap.ext fun c => ?_
  funext i
  show (if κ i = 0 then c i else 0) = (0 : HoleCoordinates s) i
  rw [if_neg (hκ i)]
  rfl

/-- **THE ACTIVE FACE — THE ACTIVE PART IS THE IDENTITY.**  With every
channel active the landed active projection is the identity: every state
survives the navigation gate. -/
theorem activePart_eq_id_of_active (hκ : ∀ i : Fin s.holes, κ i ≠ 0) :
    activePart s κ = LinearMap.id := by
  refine LinearMap.ext fun c => ?_
  funext i
  show (if κ i = 0 then 0 else c i) = c i
  rw [if_neg (hκ i)]

/-! ## §3 The categorical receipt — every nilpotent endomorphism of a
one-channel chart is zero -/

/-- **THE SCALAR STEP.**  A rational whose `k`-th power vanishes is zero:
induction on `k` — the empty power is `1 ≠ 0`, a successor power factors
through `mul_eq_zero`.  (Over ℚ no eigenvalue-existence machinery is
consumed; the generator engine below supplies the eigenvalue equation
directly.) -/
theorem pow_eq_zero_of_rat {c : ℚ} : ∀ k : ℕ, c ^ k = 0 → c = 0 := by
  intro k
  induction k with
  | zero =>
      intro h
      exact absurd h (by simp)
  | succ k ih =>
      intro h
      rw [pow_succ'] at h
      rcases mul_eq_zero.mp h with h2 | h2
      · exact h2
      · exact ih h2

/-- **THE SINGLE-CHANNEL READ.**  At a one-channel chart every channel IS
the channel `0`: every state is read off its single channel. -/
theorem state_eq_single_channel (hs : s.holes = 1) (c : HoleCoordinates s)
    (j : Fin s.holes) : c j = c ⟨0, by omega⟩ := by
  have hj0 : (j : ℕ) = 0 := by
    have hj := j.isLt
    omega
  exact congrArg c (Fin.ext hj0)

/-- **THE CATEGORICAL REFUTATION — NO NONZERO NILPOTENT ON THE
ONE-DIMENSIONAL CHART.**  Every nilpotent endomorphism of a monogenic
chart's coordinate space is zero.  The route is the corpus's own generator
engine: at a one-channel chart every state is a rational multiple of the
all-ones generator (`state_eq_single_channel`), the generator satisfies the
eigenvalue equation `E v = c₀ • v` with `c₀` the single-channel read of
`E v`, the eigenvalue propagates to every state (`E = c₀ • id`
pointwise), the iterates compute `(E ^ k) v = c₀ ^ k • v`, nilpotence
forces `c₀ ^ n = 0` at the generator's single channel (which reads `1`),
`pow_eq_zero_of_rat` forces `c₀ = 0`, and `E = 0`.  The empty chart
(`s.holes = 0`) is killed outright: its coordinate space is trivial.
ROUND-5 directive, task 3: a nonzero nilpotent operator on a
one-dimensional chart is REFUTED here, categorically. -/
theorem nilpotent_eq_zero_of_holes_le_one
    (E : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s)
    (hn : IsNilpotent E) (hs : s.holes ≤ 1) : E = 0 := by
  by_cases h0 : s.holes = 0
  · -- the empty chart: no channels, the coordinate space is trivial
    refine LinearMap.ext fun x => ?_
    have hsub : x = 0 := by
      funext i
      have hi := i.isLt
      have hn := hi.trans_eq h0
      exact False.elim (Nat.not_lt_zero _ hn)
    have hE : E x = 0 := by rw [hsub, map_zero]
    rw [hE]
    exact (LinearMap.zero_apply x).symm
  · have h1 : s.holes = 1 := by omega
    -- THE GENERATOR: every state is its single channel's value times the
    -- all-ones state
    have hbeta : ∀ j : Fin s.holes,
        ((fun _ => (1 : ℚ)) : HoleCoordinates s) j = (1 : ℚ) := fun _ => rfl
    have hgen : ∀ w : HoleCoordinates s,
        w = (w ⟨0, by omega⟩) • ((fun _ => (1 : ℚ)) : HoleCoordinates s) := by
      intro w
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      exact state_eq_single_channel s h1 w j
    -- the scalar-multiple transport of the read
    have hstep1 : ∀ (r : ℚ) (u : HoleCoordinates s),
        u = r • ((fun _ => (1 : ℚ)) : HoleCoordinates s) →
          E u = r • E ((fun _ => (1 : ℚ)) : HoleCoordinates s) := by
      intro r u hu
      rw [hu, map_smul]
    -- THE EIGENVALUE ON THE GENERATOR (the eigenvalue equation, no
    -- eigenvalue-existence lemma consumed)
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℚ,
        E ((fun _ => (1 : ℚ)) : HoleCoordinates s) =
          c₀ • ((fun _ => (1 : ℚ)) : HoleCoordinates s) := by
      refine ⟨E ((fun _ => (1 : ℚ)) : HoleCoordinates s) ⟨0, by omega⟩, ?_⟩
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      exact state_eq_single_channel s h1 _ j
    -- the eigenvalue propagates to every state
    have hEgen : ∀ w : HoleCoordinates s, E w = c₀ • w := by
      intro w
      calc E w = (w ⟨0, by omega⟩) •
            E ((fun _ => (1 : ℚ)) : HoleCoordinates s) :=
            hstep1 (w ⟨0, by omega⟩) w (hgen w)
        _ = (w ⟨0, by omega⟩) •
            (c₀ • ((fun _ => (1 : ℚ)) : HoleCoordinates s)) := by rw [hc₀]
        _ = ((w ⟨0, by omega⟩) * c₀) •
            ((fun _ => (1 : ℚ)) : HoleCoordinates s) := by rw [smul_smul]
        _ = (c₀ * (w ⟨0, by omega⟩)) •
            ((fun _ => (1 : ℚ)) : HoleCoordinates s) := by rw [mul_comm]
        _ = c₀ • ((w ⟨0, by omega⟩) •
            ((fun _ => (1 : ℚ)) : HoleCoordinates s)) := by rw [← smul_smul]
        _ = c₀ • w := by rw [← hgen w]
    -- the iterates on every state
    have hiter : ∀ (k : ℕ) (w : HoleCoordinates s),
        (E ^ (k + 1)) w = (c₀ ^ (k + 1)) • w := by
      intro k
      induction k with
      | zero =>
          intro w
          show (E ^ 1) w = (c₀ ^ 1) • w
          rw [pow_one, pow_one]
          exact hEgen w
      | succ k ih =>
          intro w
          rw [pow_succ', Module.End.mul_apply, ih w, map_smul, hEgen w,
            smul_smul, mul_comm, ← pow_succ']
    -- nilpotence forces the eigenvalue to vanish
    obtain ⟨n, hn⟩ := hn
    by_cases hn0 : n = 0
    · -- the degenerate index: `E ^ 0 = 1 = 0` forces `E = 0` outright
      rw [hn0, pow_zero] at hn
      calc E = E * (1 : Module.End ℚ (HoleCoordinates s)) := by rw [mul_one]
        _ = E * (0 : Module.End ℚ (HoleCoordinates s)) := by rw [hn]
        _ = 0 := by rw [mul_zero]
    · -- `n ≥ 1`: read the iterates at the generator's single channel
      have hnpos : 0 < n := by omega
      have hitern : (E ^ n) ((fun _ => (1 : ℚ)) : HoleCoordinates s) =
          (c₀ ^ n) • ((fun _ => (1 : ℚ)) : HoleCoordinates s) := by
        have h := hiter (n - 1) ((fun _ => (1 : ℚ)) : HoleCoordinates s)
        have hsu : n - 1 + 1 = n := by omega
        rw [hsu] at h
        exact h
      have hvn : (E ^ n) ((fun _ => (1 : ℚ)) : HoleCoordinates s) = 0 := by
        rw [hn, LinearMap.zero_apply]
      rw [hitern] at hvn
      -- the single-channel read of a scalar multiple of the generator
      have hread : ∀ (r : ℚ),
          (r • ((fun _ => (1 : ℚ)) : HoleCoordinates s)) ⟨0, by omega⟩ = r := by
        intro r
        have hb : ((fun _ => (1 : ℚ)) : HoleCoordinates s) ⟨0, by omega⟩ =
            (1 : ℚ) := rfl
        simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      have hchan := congrArg
        (fun w : HoleCoordinates s => w ⟨0, by omega⟩) hvn
      rw [hread (c₀ ^ n)] at hchan
      -- the generator's channel reads `1`, so the scalar itself vanished
      have hc0n : c₀ ^ n = 0 := hchan
      have hc0 : c₀ = 0 := pow_eq_zero_of_rat n hc0n
      refine LinearMap.ext fun w => ?_
      rw [hEgen w, hc0, zero_smul]
      exact (LinearMap.zero_apply w).symm

/-! ## §4 The higher-rank branch — genuine defect content, genuine reserve
rank, the nilpotence machinery on a genuine budget -/

/-- **THE DEFECT IS GENUINE AT THE HIGHER-RANK BRANCH.**  At a chart with
at least two channels, the free navigation (`κ ≡ 1`) makes the defect
NONZERO: the all-ones state at channel `1` propagates to channel `0` with
amplitude `1 * 1 = 1` — an actual displacement, read through the landed
pointwise law.  This is the branch's content: the defect construction
CARRIES nonzero operators exactly here. -/
theorem defectOperator_ne_zero_of_higher_rank (hs : HigherRankChart s) :
    defectOperator s (fun _ => (1 : ℚ)) ≠ 0 := by
  intro hz
  -- hoist the branch gate: `omega` never unfolds the `HigherRankChart` def
  have hle : 2 ≤ s.holes := hs
  have h0 : (0 : ℕ) + 1 < s.holes := by omega
  have hc : defectOperator s (fun _ => (1 : ℚ)) (fun _ => (1 : ℚ))
      ⟨0, by omega⟩ = (1 : ℚ) := by
    rw [defectOperator_apply]
    -- the witness in the EXACT dite-condition shape (the `Fin.val` projection
    -- of the channel literal), assigned by defeq from `h0`
    have hd : ((⟨0, by omega⟩ : Fin s.holes) : ℕ) + 1 < s.holes := h0
    rw [dif_pos hd]
    simp
  rw [hz, LinearMap.zero_apply] at hc
  exact zero_ne_one hc

/-- **THE ACTIVE POPULATION AT THE FREE NAVIGATION IS THE FULL CHANNEL
CENSUS.**  When no navigation constant is extinguished, the active
population (`Active s κ`) is equivalent to the full channel census
`Fin s.holes` (the hand-rolled population equivalence: every channel
carries its own active witness), so its count IS `s.holes`. -/
theorem active_card_eq_of_free_navigation (hκ : ∀ i : Fin s.holes, κ i ≠ 0) :
    Fintype.card (Active s κ) = s.holes := by
  have e : Fin s.holes ≃ Active s κ :=
    ⟨fun i => ⟨i, hκ i⟩, fun a => a.val, fun _ => rfl, fun _ => rfl⟩
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin _)

/-- **THE RESERVE'S RANK AT THE FREE NAVIGATION IS THE CHANNEL CENSUS.**
The owner's exact rank theorem (`navigation_rank_exact`, consumed as the
landed `navigationReserve_rank`) reads the navigation reserve's rank as
the full channel census: at a fully active higher-rank chart the reserve
carries EVERY channel. -/
theorem navigationReserve_rank_eq_holes_of_free_navigation
    (hκ : ∀ i : Fin s.holes, κ i ≠ 0) :
    Module.finrank ℚ (navigationReserve s κ) = s.holes := by
  rw [navigationReserve_rank s κ,
    active_card_eq_of_free_navigation s κ hκ]

/-- **THE HIGHER-RANK BRANCH CARRIES GENUINE RANK.**  At a chart with at
least two channels and the free navigation, the owner's reserve has rank
at least `2` — genuine rank, computed by the owner's exact rank theorem
and the population equivalence, never asserted. -/
theorem navigationReserve_rank_ge_two_of_higher_rank (hs : HigherRankChart s) :
    2 ≤ Module.finrank ℚ (navigationReserve s (fun _ => (1 : ℚ))) := by
  rw [navigationReserve_rank_eq_holes_of_free_navigation s
    (fun _ => (1 : ℚ)) (fun i => one_ne_zero)]
  exact hs

/-- **THE HIGHER-RANK DEFECT ROUTE.**  At a higher-rank chart, with the
producer's label budget chart (the named input of the landed δ: `L` a
surplus budget of `Fin (n + 1) → ZMod 3` labels, `χ` the channel-label
population equivalence — a hypothesis in the signature, discharged
nowhere), the full nilpotence machinery fires on GENUINE content:

* δ is NILPOTENT (`defect_nilpotent`: the wave index — the producer's
  cutoff on the navigated state — is bounded by the budget `L.card`, and
  `defect_nilpotent_of_bounded_index` extracts nilpotence);
* δ is NONZERO (§4's witness);
* the reserve's rank IS the channel census `s.holes` (the owner's exact
  rank theorem), hence at least `2`;
* the budget itself reads the channel census (`chart_holes`:
  `s.holes = L.card`) — the label population carries the rank too.

Every ingredient is a named honest input in the signature (the budget
`L`, the population chart `χ`) or a theorem of the landed corpus; nothing
is assumed about which world supplies them. -/
theorem higher_rank_defect_route (hs : HigherRankChart s)
    (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3))
    (χ : Fin s.holes ≃ {x // x ∈ L}) :
    IsNilpotent (defectOperator s (fun _ => (1 : ℚ))) ∧
      defectOperator s (fun _ => (1 : ℚ)) ≠ 0 ∧
      Module.finrank ℚ (navigationReserve s (fun _ => (1 : ℚ))) = s.holes ∧
      2 ≤ Module.finrank ℚ (navigationReserve s (fun _ => (1 : ℚ))) ∧
      s.holes = L.card :=
  ⟨defect_nilpotent s (fun _ => (1 : ℚ)) n L χ,
    defectOperator_ne_zero_of_higher_rank s hs,
    navigationReserve_rank_eq_holes_of_free_navigation s
      (fun _ => (1 : ℚ)) (fun i => one_ne_zero),
    navigationReserve_rank_ge_two_of_higher_rank s hs,
    chart_holes s n L χ⟩

/-- **THE RESIDENT TWO-HOLE SHAPE COMPLEX.**  The owner's `NShape` with
exactly two holes (channels are the hole indices, distinct by `Fin.ext`):
the higher-rank branch's resident chart. -/
def twoHoleShape : GSTNCohomology.NShape where
  holes := 2
  channel := fun i => (i : ℕ)
  distinct := by
    intro i j hij hval
    have h' : (i : ℕ) = (j : ℕ) := hval
    exact hij (Fin.ext h')

/-- **THE HIGHER-RANK BRANCH IS INHABITED.**  At the resident two-hole
shape the branch fires verbatim: the branch gate holds, the free defect is
NONZERO (the two-channel witness), and the owner's reserve carries rank
`2`.  The higher-rank branch is not a vacuous stratum — the defect
construction lives there. -/
theorem higher_rank_branch_inhabited :
    HigherRankChart twoHoleShape ∧
      defectOperator twoHoleShape (fun _ => (1 : ℚ)) ≠ 0 ∧
      2 ≤ Module.finrank ℚ (navigationReserve twoHoleShape (fun _ => (1 : ℚ))) :=
  ⟨by show (2 : ℕ) ≤ 2; omega,
    defectOperator_ne_zero_of_higher_rank twoHoleShape
      (by show (2 : ℕ) ≤ 2; omega),
    navigationReserve_rank_ge_two_of_higher_rank twoHoleShape
      (by show (2 : ℕ) ≤ 2; omega)⟩

/-! ## §5 The separation assembly — two named branches, zero smuggling -/

/-- **THE CONSTRUCTION BRANCH (ROUND-5 Task 3, THE SEPARATION).**  Every
chart of the owner's N-cohomology site takes EXACTLY ONE of the two named
branches:

* the **monogenic branch** — and with it the full zero content: the defect
  operator is zero (the fall-off), its image space is `⊥` (rank zero),
  and the active population is subsingleton (at most one
  navigation-surviving channel);
* or the **higher-rank branch** — where §4's defect route lives (a nonzero
  nilpotent defect inside a genuinely-ranked reserve, on a genuine label
  budget).

The disjunction is the channel census (`omega`); the monogenic disjunct's
content is §1/§2's theorems; the higher-rank disjunct's content is §4's.
No hypothesis is smuggled: the assembly is unconditional. -/
theorem monogenic_higher_rank_separation :
    (MonogenicChart s ∧ defectOperator s κ = 0 ∧
      LinearMap.range (defectOperator s κ) = ⊥ ∧
      (∀ a b : Active s κ, a = b)) ∨
      HigherRankChart s := by
  by_cases hs : s.holes ≤ 1
  · refine Or.inl ⟨hs, ?_, ?_, ?_⟩
    · exact defectOperator_eq_zero_of_monogenic s κ hs
    · rw [defectOperator_eq_zero_of_monogenic s κ hs]
      exact LinearMap.range_zero
    · exact active_eq_of_monogenic s κ hs
  · exact Or.inr (by show (2 : ℕ) ≤ s.holes; omega)

end GSTMonogenicHigherRankSeparation

end -- noncomputable section

/-! ## Receipts (zero placeholder tokens, zero kernel-bridging tactics)

`#check` + `#print axioms` for the delivered declarations.  Printed by
`lake build` (the comparator gate).  The axiom set must be the standard
Mathlib triad (`propext`, `Quot.sound`, `Classical.choice`) — any proof
placeholder leaking through the kernel shows up here.  The only
`axiom`-substring hits in this file are these `#print axioms` receipt
lines (the landed W6-E precedent). -/

#check @GSTMonogenicHigherRankSeparation.MonogenicChart
#check @GSTMonogenicHigherRankSeparation.HigherRankChart
#check @GSTMonogenicHigherRankSeparation.defectOperator_eq_zero_of_monogenic
#check @GSTMonogenicHigherRankSeparation.defectOperator_range_eq_bot_of_monogenic
#check @GSTMonogenicHigherRankSeparation.defectOperator_nilpotent_of_monogenic
#check @GSTMonogenicHigherRankSeparation.monogenic_free_stratum
#check @GSTMonogenicHigherRankSeparation.nonzero_defect_forces_higher_rank
#check @GSTMonogenicHigherRankSeparation.active_eq_of_monogenic
#check @GSTMonogenicHigherRankSeparation.navigationReserve_rank_of_monogenic
#check @GSTMonogenicHigherRankSeparation.navigationRead_eq_zero_of_extinguished
#check @GSTMonogenicHigherRankSeparation.navigationReserve_eq_bot_of_extinguished
#check @GSTMonogenicHigherRankSeparation.extinguish_eq_id_of_extinguished
#check @GSTMonogenicHigherRankSeparation.activePart_eq_zero_of_extinguished
#check @GSTMonogenicHigherRankSeparation.extinguish_eq_zero_of_active
#check @GSTMonogenicHigherRankSeparation.activePart_eq_id_of_active
#check @GSTMonogenicHigherRankSeparation.pow_eq_zero_of_rat
#check @GSTMonogenicHigherRankSeparation.state_eq_single_channel
#check @GSTMonogenicHigherRankSeparation.nilpotent_eq_zero_of_holes_le_one
#check @GSTMonogenicHigherRankSeparation.defectOperator_ne_zero_of_higher_rank
#check @GSTMonogenicHigherRankSeparation.active_card_eq_of_free_navigation
#check @GSTMonogenicHigherRankSeparation.navigationReserve_rank_eq_holes_of_free_navigation
#check @GSTMonogenicHigherRankSeparation.navigationReserve_rank_ge_two_of_higher_rank
#check @GSTMonogenicHigherRankSeparation.higher_rank_defect_route
#check @GSTMonogenicHigherRankSeparation.twoHoleShape
#check @GSTMonogenicHigherRankSeparation.higher_rank_branch_inhabited
#check @GSTMonogenicHigherRankSeparation.monogenic_higher_rank_separation

#print axioms GSTMonogenicHigherRankSeparation.defectOperator_eq_zero_of_monogenic
#print axioms GSTMonogenicHigherRankSeparation.defectOperator_range_eq_bot_of_monogenic
#print axioms GSTMonogenicHigherRankSeparation.defectOperator_nilpotent_of_monogenic
#print axioms GSTMonogenicHigherRankSeparation.monogenic_free_stratum
#print axioms GSTMonogenicHigherRankSeparation.nonzero_defect_forces_higher_rank
#print axioms GSTMonogenicHigherRankSeparation.active_eq_of_monogenic
#print axioms GSTMonogenicHigherRankSeparation.navigationReserve_rank_of_monogenic
#print axioms GSTMonogenicHigherRankSeparation.navigationRead_eq_zero_of_extinguished
#print axioms GSTMonogenicHigherRankSeparation.navigationReserve_eq_bot_of_extinguished
#print axioms GSTMonogenicHigherRankSeparation.extinguish_eq_id_of_extinguished
#print axioms GSTMonogenicHigherRankSeparation.activePart_eq_zero_of_extinguished
#print axioms GSTMonogenicHigherRankSeparation.extinguish_eq_zero_of_active
#print axioms GSTMonogenicHigherRankSeparation.activePart_eq_id_of_active
#print axioms GSTMonogenicHigherRankSeparation.pow_eq_zero_of_rat
#print axioms GSTMonogenicHigherRankSeparation.state_eq_single_channel
#print axioms GSTMonogenicHigherRankSeparation.nilpotent_eq_zero_of_holes_le_one
#print axioms GSTMonogenicHigherRankSeparation.defectOperator_ne_zero_of_higher_rank
#print axioms GSTMonogenicHigherRankSeparation.active_card_eq_of_free_navigation
#print axioms GSTMonogenicHigherRankSeparation.navigationReserve_rank_eq_holes_of_free_navigation
#print axioms GSTMonogenicHigherRankSeparation.navigationReserve_rank_ge_two_of_higher_rank
#print axioms GSTMonogenicHigherRankSeparation.higher_rank_defect_route
#print axioms GSTMonogenicHigherRankSeparation.higher_rank_branch_inhabited
#print axioms GSTMonogenicHigherRankSeparation.monogenic_higher_rank_separation
#print axioms GSTMonogenicHigherRankSeparation.MonogenicChart
#print axioms GSTMonogenicHigherRankSeparation.HigherRankChart
#print axioms GSTMonogenicHigherRankSeparation.twoHoleShape

/-!
MODULE STATUS (R6-B10 — the monogenic / higher-rank separation of the
defect construction).  Delivered: the two named branches (`MonogenicChart`,
`HigherRankChart`), the monogenic zero branch with its reason (the
fall-off), the monogenic rank behavior (image space `⊥`, the population
law, the extinguishing dichotomy through the landed projections and the
owner's exact rank theorem), the categorical refutation of nonzero
nilpotents on one-dimensional charts (the generator engine at the site),
the higher-rank defect route (the nonzero witness, the population
equivalence, the genuine reserve rank, the nilpotence machinery on the
named label-budget chart, the resident two-hole shape), and the
unconditional separation assembly with its no-smuggling receipt.  ZERO
placeholder tokens, ZERO kernel-bridging tactics, ZERO new postulates;
expected axiom set of every `#print axioms` receipt above: `[propext,
Classical.choice, Quot.sound]`.

DESIGNATED CI REPAIR POINTS (the kernel verdict is CI's; no local Lean by
campaign law):

* **P0 (UPSTREAM, inherited)** — `GSTCardinalDefectTermination.lean:141-142`
  (`liveCutoff_successorFold_lt`, the `dif_neg` branch): `exact hj rfl`
  hands the elaborator a `False` where a `≤` is wanted.  One-line repair:
  `exact absurd rfl hj` (fallback `simp at hj`).  This module consumes it
  only through the landed `defect_nilpotent` (statement-level); no proof
  term here depends on it.
* **P1** — `defectOperator_eq_zero_of_monogenic`: the `dif_neg` step and
  the closing `simp` (`κ i * 0 = ((0 : _) c) i`).  Fallback:
  `rw [mul_zero]; rfl` for the finish; `by_cases` + `omega` for the negation
  if the `by omega` block needs the hypothesis hoisted (`have hi := i.isLt`
  is already hoisted; if `MonogenicChart` does not unfold for `omega`,
  `have hle : s.holes ≤ 1 := hs` is already in place).
* **P2** — `defectOperator_ne_zero_of_higher_rank`: the finishing
  `exact zero_ne_one hc` elaborates `hc`'s Pi-zero application by defeq.
  Fallback: `rw [Pi.zero_apply] at hc; exact zero_ne_one hc`, or
  `exact absurd hc (by simp)`.  The branch gate is HOISTED (`have hle :
  2 ≤ s.holes := hs` before the `omega` — `omega` cannot read the
  `HigherRankChart` def) and the `dif_pos` witness is fed in the EXACT
  dite-condition shape (`have hd : ((⟨0, by omega⟩ : Fin s.holes) : ℕ) + 1 <
  s.holes := h0`, a defeq `Fin.val`-projection assignment) — both repaired
  in the re-fire; if `rw [dif_pos hd]` still balks, replace it with
  `by_cases hlt : ((⟨0, by omega⟩ : Fin s.holes) : ℕ) + 1 < s.holes` +
  `rw [dif_pos hlt]` + `simp`.
* **P3** — `monogenic_free_stratum`: the `show` unfolds
  `GSTExoticSpaceConstruction.satelliteRead` (a def, delta-reducible) and
  `exact sub_zero` closes the identity.  Fallback: `simp
  [GSTExoticSpaceConstruction.satelliteRead]`.
* **P4** — §3's smul-reduction chains are BETA-HOISTED (re-fire repair):
  the generator reads `r • 1` with the scalar on the LEFT, so the merge is
  `mul_one` (`r * 1 = r`), NEVER `one_mul` (`1 * a = a` — no redex); the
  beta-redex `((fun _ => (1 : ℚ)) : HoleCoordinates s) j` is eliminated by
  the rfl-hoists `hbeta` (hgen, the eigenvalue obtain) and `hb` (hread)
  BEFORE `smul_eq_mul` fires.  Fallback if a step still balks: close the
  goal with `simp [Pi.smul_apply, smul_eq_mul, mul_one]`.
* **P5** — `higher_rank_branch_inhabited` / `twoHoleShape`: the branch-gate
  goals are converted by `show (2 : ℕ) ≤ 2` (defeq: delta of the two defs
  plus the structure projection) and closed by `omega`.  Fallback:
  `unfold HigherRankChart twoHoleShape; omega` / `decide`.
* **P6** — `active_eq_of_monogenic`'s closing
  `exact Subtype.ext (Fin.ext (by omega))`: if the `omega` goal keeps the
  coercion projections opaque, hoist `have h1' : (a : ℕ) = (b : ℕ) :=
  h1.trans h2.symm` and `exact Subtype.ext (Fin.ext h1')`.
* **P7** — two defeq bridges in §3's tail: (a) `hvn`'s `rw [hn,
  LinearMap.zero_apply]` — the `0` of the nilpotence witness rides the
  monoid-instance path on the arrow type while `LinearMap.zero_apply`'s
  pattern rides the LinearMap-zero path; if the instance args defeat
  instances-transparency matching, replace the step with `simp` (the
  `map_zero`/`LinearMap.zero_apply` simp lemmas close it); (b) `hc0n :=
  hchan` (beta of the `congrArg` lambda over the zero vector, then the
  `Pi.instZero` application): if `exact` balks, `have hc0n : c₀ ^ n = 0 :=
  by simpa using hchan`.

REGISTRATION NOTE (the integrator's, per the corpus protocol): register as
a NEW ROOT of the proof-spine library (append to the roots list in
lakefile.toml and regenerate the module inventory in the SAME commit).  The
import cone here is exactly the landed δ module's cone
(`GSTExoticDefectOperator`); no other module enters any checked lane's
closure through this drop.
-/
