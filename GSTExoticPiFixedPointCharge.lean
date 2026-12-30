import GSTExoticDefectOperator
import GSTCardinalDefectTermination

/-!
# THE EXOTIC Π CHARGE AS A CARDINAL FIXED-POINT COUNT (alien arm, ROUND-5 Task 3)

The exotic projection Π is the satellite read `satelliteRead δ = id - δ`
(`GSTExoticSpaceConstruction.lean:18`).  Its action on the navigated state
`ν := navigationRead s κ c` is THE EXOTIC Π READ.  The **exotic Π charge**
is FORGED as the cardinal fixed-point count of that action: the number of
N-hole channels on which the projection acts trivially
(`satelliteRead δ ν i = ν i`) — the count of channels the defect operator
does not touch.  By the satellite law `satelliteRead δ ν i = ν i - δ ν i`
this is exactly the count of channels with `δ ν i = 0`, so the charge
DETECTS the defect's support: the complement of the live propagation
channels `κ i * κ (i+1) * ν (i+1)` of `defectOperator_apply`.

DETECTION LAWS (the count is never defined to be zero — it reads the
defect, answering the ROUND-5 Task 3 charge law):
* `exoticPiCharge_ledger` — charge + support card = `s.holes`
  (the exact complementary count ledger);
* `exoticPiCharge_eq_full_iff` — full charge ↔ the defect annihilates
  the navigated state (vanishing detection);
* `exoticPiCharge_lt_iff` — charge < `s.holes` ↔ a live defect channel
  exists (the charge-detection-NONVANISHING law of the debt map);
* `exoticPiCharge_of_waveIndex_zero` — the index-zero sector of the
  cardinal wave defect carries the full charge (the corpus `annihilation`
  field read through the count);
* `defectSupport_iff` — the support is the live successor-pair set
  (κ i, κ (i+1), c (i+1) all live) — the pointwise propagation law;
* `exoticPiCharge_ledger_on_budget` /
  `exoticPiCharge_budget_surpass_ternary` — the ledger rides the
  producer's surplus label budget (`3 ^ n < L.card`), the radix
  recurrence's receipt transported to the fixed-point count.

TWIN IDIOMS (kernel-green): the owner's fixed-point characterization shape
`GSTGraphV2OmniversalCore.eventStable_iff_closure_fixedPoint`
(GSTGraphV2OmniversalCore.lean:225 — a detection law IS an iff through a
fixed-point read); the owner's live-channel counting idiom `liveCutoff`
(GSTCardinalDefectTermination.lean:123 — the Finset filter on live
channels); the owner's `push Not`/`funext` witness extraction
(GSTOwnerExoticMixedReceipt.lean:88-90).

KERNEL LEDGER: no proof placeholders, no new kernel postulates, no native
decision procedures; the kernel verdict is CI's (repo law: no local Lean).
DESIGNATED CI REPAIR POINTS are listed at the end of the file.
-/

noncomputable section
namespace GSTExoticPiFixedPointCharge

open GSTExoticDefectOperator GSTExoticSpaceConstruction GSTCardinalDefectTermination
open GSTNCohomologyV3 GSTNCohomology
open scoped BigOperators

variable (s : GSTNCohomology.NShape) (κ : Fin s.holes → ℚ)

/-! ## §1 The forge: the fixed-point read of the exotic projection -/

/-- The satellite split at one channel: the exotic projection reads
`b i - E b i` (the satellite law, the kernel-green simp set of
`GSTExoticSpaceConstruction.satellite_charge_vanishes`, lines 33-34). -/
theorem satelliteRead_apply (E : HoleCoordinates s →ₗ[ℚ] HoleCoordinates s)
    (b : HoleCoordinates s) (i : Fin s.holes) :
    satelliteRead E b i = b i - E b i := by
  simp [satelliteRead, LinearMap.sub_apply, LinearMap.id_apply]

/-- **THE FIXED-POINT CHANNELS OF THE EXOTIC PROJECTION**: the N-hole
channels where `satelliteRead δ` acts trivially on the navigated state. -/
def piFixedPoints (c : HoleCoordinates s) : Finset (Fin s.holes) :=
  Finset.univ.filter (fun i =>
    satelliteRead (defectOperator s κ) (navigationRead s κ c) i
      = navigationRead s κ c i)

/-- **THE EXOTIC Π CHARGE**: the cardinal fixed-point count of the exotic
projection's action on the navigated state — the owner's live-channel
counting idiom, pointed at the fixed channels of the exotic read. -/
def exoticPiCharge (c : HoleCoordinates s) : ℕ := (piFixedPoints s κ c).card

/-- **THE DEFECT'S SUPPORT**: the channels where the defect operator
moves the navigated state. -/
def defectSupport (c : HoleCoordinates s) : Finset (Fin s.holes) :=
  Finset.univ.filter (fun i =>
    defectOperator s κ (navigationRead s κ c) i ≠ 0)

/-- The cardinal of the defect's support. -/
def defectSupportCard (c : HoleCoordinates s) : ℕ := (defectSupport s κ c).card

/-- **THE FIXED-POINT BRIDGE** (the satellite law as a count): a channel
is fixed by the exotic projection exactly where the defect acts
trivially on it. -/
theorem piFixed_mem_iff (c : HoleCoordinates s) (i : Fin s.holes) :
    i ∈ piFixedPoints s κ c ↔
      defectOperator s κ (navigationRead s κ c) i = 0 := by
  simp only [piFixedPoints, Finset.mem_filter, Finset.mem_univ, true_and,
    satelliteRead_apply]
  constructor
  · intro h
    linarith
  · intro h
    rw [h, sub_zero]

/-- **THE FIXED-POINT SPACE IS THE DEFECT'S EXTINGUISHED SECTOR**: a
state is fixed by the exotic projection (as a whole) exactly when it
lies in the defect's kernel — the owner's extinguished-channel `ker`
idiom (`GSTExoticDefectOperator.extinguish_mem_ker`, line 338). -/
theorem satellite_fixed_iff_ker (b : HoleCoordinates s) :
    satelliteRead (defectOperator s κ) b = b ↔
      b ∈ LinearMap.ker (defectOperator s κ) := by
  rw [LinearMap.mem_ker, satelliteRead, LinearMap.sub_apply, LinearMap.id_apply]
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    rw [Pi.sub_apply] at hi
    have hzi : defectOperator s κ b i = 0 := by linarith
    simpa only [Pi.zero_apply] using hzi
  · intro h
    rw [h, sub_zero]

/-! ## §2 The detection laws: the count reads the defect's support -/

/-- Support membership, unfolded. -/
theorem defectSupport_mem_iff (c : HoleCoordinates s) (i : Fin s.holes) :
    i ∈ defectSupport s κ c ↔
      defectOperator s κ (navigationRead s κ c) i ≠ 0 := by
  simp only [defectSupport, Finset.mem_filter, Finset.mem_univ, true_and]

/-- **THE COUNT DETECTS THE DEFECT'S VANISHING**: the support card is
zero exactly when the defect annihilates the navigated state. -/
theorem defectSupportCard_eq_zero_iff (c : HoleCoordinates s) :
    defectSupportCard s κ c = 0 ↔
      defectOperator s κ (navigationRead s κ c) = 0 := by
  constructor
  · intro h
    by_contra hne
    have hex : ∃ i, defectOperator s κ (navigationRead s κ c) i ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hne (funext hn)
    obtain ⟨i, hi⟩ := hex
    have hpos : 0 < defectSupportCard s κ c :=
      Finset.card_pos.mpr ⟨i, (defectSupport_mem_iff s κ c i).mpr hi⟩
    omega
  · intro h
    by_contra hcard
    have hpos : 0 < defectSupportCard s κ c := by omega
    obtain ⟨i, hmem⟩ := Finset.card_pos.mp hpos
    have hi : defectOperator s κ (navigationRead s κ c) i ≠ 0 :=
      (defectSupport_mem_iff s κ c i).mp hmem
    rw [h] at hi
    simp at hi

/-- **THE COUNT LEDGER**: the fixed-point charge and the defect support
are complementary counts of the N-hole channels.  Forged through the
owner's `Finset.card_filter` sum route (no complement-filter name is
consumed; every step is a kernel-green corpus lemma). -/
theorem exoticPiCharge_ledger (c : HoleCoordinates s) :
    exoticPiCharge s κ c + defectSupportCard s κ c = s.holes := by
  classical
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin s.holes)),
      ((if satelliteRead (defectOperator s κ) (navigationRead s κ c) i
          = navigationRead s κ c i then (1:ℕ) else 0) +
        (if defectOperator s κ (navigationRead s κ c) i ≠ 0
          then (1:ℕ) else 0)) = 1 := by
    intro i _
    by_cases hq : defectOperator s κ (navigationRead s κ c) i ≠ 0
    · have hp : ¬ (satelliteRead (defectOperator s κ) (navigationRead s κ c) i
          = navigationRead s κ c i) :=
        fun h => hq (sub_eq_self.mp ((satelliteRead_apply s _ _ i).symm.trans h))
      simp [hp, hq]
    · have hp : satelliteRead (defectOperator s κ) (navigationRead s κ c) i
          = navigationRead s κ c i :=
        by rw [satelliteRead_apply, not_ne_iff.mp hq, sub_zero]
      simp [hp, hq]
  calc exoticPiCharge s κ c + defectSupportCard s κ c
      = (Finset.univ.filter (fun i : Fin s.holes =>
          satelliteRead (defectOperator s κ) (navigationRead s κ c) i
            = navigationRead s κ c i)).card +
        (Finset.univ.filter (fun i : Fin s.holes =>
          defectOperator s κ (navigationRead s κ c) i ≠ 0)).card := rfl
    _ = (∑ i ∈ (Finset.univ : Finset (Fin s.holes)),
          (if satelliteRead (defectOperator s κ) (navigationRead s κ c) i
            = navigationRead s κ c i then (1:ℕ) else 0)) +
        (∑ i ∈ (Finset.univ : Finset (Fin s.holes)),
          (if defectOperator s κ (navigationRead s κ c) i ≠ 0
            then (1:ℕ) else 0)) := by
          rw [show (Finset.univ.filter (fun i : Fin s.holes =>
              satelliteRead (defectOperator s κ) (navigationRead s κ c) i
                = navigationRead s κ c i)).card =
            ∑ i ∈ (Finset.univ : Finset (Fin s.holes)),
              (if satelliteRead (defectOperator s κ) (navigationRead s κ c) i
                = navigationRead s κ c i then (1:ℕ) else 0) from
            Finset.card_filter _ _,
          show (Finset.univ.filter (fun i : Fin s.holes =>
              defectOperator s κ (navigationRead s κ c) i ≠ 0)).card =
            ∑ i ∈ (Finset.univ : Finset (Fin s.holes)),
              (if defectOperator s κ (navigationRead s κ c) i ≠ 0
                then (1:ℕ) else 0) from
            Finset.card_filter _ _]
    _ = ∑ i ∈ (Finset.univ : Finset (Fin s.holes)),
          ((if satelliteRead (defectOperator s κ) (navigationRead s κ c) i
            = navigationRead s κ c i then (1:ℕ) else 0) +
          (if defectOperator s κ (navigationRead s κ c) i ≠ 0
            then (1:ℕ) else 0)) := by
          simp only [Finset.sum_add_distrib]
    _ = ∑ i ∈ (Finset.univ : Finset (Fin s.holes)), (1:ℕ) :=
        Finset.sum_congr rfl hterm
    _ = s.holes := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          simp

/-- **THE FULL-CHARGE DETECTION LAW**: the exotic Π charge is total
exactly when the defect operator annihilates the navigated state. -/
theorem exoticPiCharge_eq_full_iff (c : HoleCoordinates s) :
    exoticPiCharge s κ c = s.holes ↔
      defectOperator s κ (navigationRead s κ c) = 0 := by
  have hled := exoticPiCharge_ledger s κ c
  constructor
  · intro hfull
    have hs0 : defectSupportCard s κ c = 0 := by omega
    exact (defectSupportCard_eq_zero_iff s κ c).mp hs0
  · intro hz
    have hs0 : defectSupportCard s κ c = 0 :=
      (defectSupportCard_eq_zero_iff s κ c).mpr hz
    omega

/-- **THE NONVANISHING DETECTION LAW** (the ROUND-5 Task 3 charge law):
the charge drops below the channel count exactly when the defect has a
live channel on the navigated state. -/
theorem exoticPiCharge_lt_iff (c : HoleCoordinates s) :
    exoticPiCharge s κ c < s.holes ↔
      ∃ i, defectOperator s κ (navigationRead s κ c) i ≠ 0 := by
  have hled := exoticPiCharge_ledger s κ c
  constructor
  · intro hlt
    by_contra hn
    push Not at hn
    have hfull := (exoticPiCharge_eq_full_iff s κ c).mpr (funext hn)
    omega
  · intro hne
    obtain ⟨i, hi⟩ := hne
    have hpos : 0 < defectSupportCard s κ c :=
      Finset.card_pos.mpr ⟨i, (defectSupport_mem_iff s κ c i).mpr hi⟩
    omega

/-! ## §3 The cardinal-wave composition -/

/-- **THE INDEX-ZERO SECTOR CARRIES THE FULL CHARGE**: on the wave-index
zero sector of the cardinal wave defect (the producer's cutoff read on
the navigated state), the exotic projection fixes every channel — the
corpus annihilation field read through the fixed-point count. -/
theorem exoticPiCharge_of_waveIndex_zero (c : HoleCoordinates s)
    (h : (defectOperator_cardinalWaveDefect s κ).waveIndex c = 0) :
    exoticPiCharge s κ c = s.holes := by
  rw [defect_waveIndex_apply] at h
  have hν0 : navigationRead s κ c = 0 := by
    funext i
    by_cases hi : navigationRead s κ c i = 0
    · exact hi
    · exfalso
      have h2 : (i : ℕ) + 1 ≤ liveCutoff (navigationRead s κ c) := by
        unfold liveCutoff
        have hm : i ∈ (Finset.univ : Finset (Fin s.holes)).filter (fun j => navigationRead s κ c j ≠ 0) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        exact Finset.le_sup (f := fun j : Fin s.holes => j.val + 1) hm
      omega
  have hz : defectOperator s κ (navigationRead s κ c) = 0 := by
    rw [hν0, map_zero]
  exact (exoticPiCharge_eq_full_iff s κ c).mpr hz

/-- **THE DEFECT'S SUPPORT IS THE LIVE SUCCESSOR-PAIR SET**: the defect
moves channel `i` exactly when both navigation constants `κ i`, `κ (i+1)`
are live AND the successor label `c (i+1)` is live — the owner's
pointwise propagation law (`defectOperator_apply`) read through the
support count. -/
theorem defectSupport_iff (c : HoleCoordinates s) (i : Fin s.holes) :
    i ∈ defectSupport s κ c ↔
      κ i ≠ 0 ∧ ∃ h : (i : ℕ) + 1 < s.holes,
        κ ⟨(i : ℕ) + 1, h⟩ ≠ 0 ∧ c ⟨(i : ℕ) + 1, h⟩ ≠ 0 := by
  rw [defectSupport_mem_iff, defectOperator_apply]
  constructor
  · intro hne
    obtain ⟨hκi, hif⟩ := mul_ne_zero_iff.mp hne
    by_cases h : (i : ℕ) + 1 < s.holes
    · simp only [dif_pos h] at hif
      obtain ⟨hκ2, hν2⟩ := mul_ne_zero_iff.mp hif
      have hc2 : c ⟨(i : ℕ) + 1, h⟩ ≠ 0 := by
        rw [navigationRead_apply] at hν2
        exact (mul_ne_zero_iff.mp hν2).2
      exact ⟨hκi, h, hκ2, hc2⟩
    · simp only [dif_neg h] at hif
      exact absurd rfl hif
  · intro ⟨hκi, h, hκ2, hc2⟩
    have hν2 : navigationRead s κ c ⟨(i : ℕ) + 1, h⟩ ≠ 0 := by
      rw [navigationRead_apply]
      exact mul_ne_zero hκ2 hc2
    simp only [dif_pos h]
    exact mul_ne_zero hκi (mul_ne_zero hκ2 hν2)

/-! ## §4 The radix budget ledger -/

/-- **THE LEDGER RIDES THE PRODUCER'S BUDGET**: on a channel-label chart
over the surplus label budget `L`, the fixed-point charge and the defect
support split the label budget `L.card` exactly. -/
theorem exoticPiCharge_ledger_on_budget (n : ℕ)
    (L : Finset (Fin (n + 1) → ZMod 3)) (χ : Fin s.holes ≃ {x // x ∈ L})
    (c : HoleCoordinates s) :
    exoticPiCharge s κ c + defectSupportCard s κ c = L.card :=
  (exoticPiCharge_ledger s κ c).trans (chart_holes s n L χ)

/-- **THE SURPLUS RECEIPT ON THE FIXED-POINT LEDGER**: when the
producer's ternary surplus `3 ^ n < L.card` rides the chart, the total
fixed-point ledger surpasses the ternary radix capacity. -/
theorem exoticPiCharge_budget_surpass_ternary (n : ℕ)
    (L : Finset (Fin (n + 1) → ZMod 3)) (χ : Fin s.holes ≃ {x // x ∈ L})
    (hs : 3 ^ n < L.card) (c : HoleCoordinates s) :
    3 ^ n < exoticPiCharge s κ c + defectSupportCard s κ c := by
  rw [exoticPiCharge_ledger_on_budget s κ n L χ c]
  exact hs

/-! ## Designated CI repair points (kernel verdict is CI's; no local Lean by repo law)

* **R1** — `piFixed_mem_iff` / `defectSupport_mem_iff`: the closing `rw`
  chains bank on rw's trailing `rfl` (Iff-refl after `true_and`).  If a
  chain stalls, append `exact Iff.rfl` (or replace the chain by
  `simp only [piFixedPoints, Finset.mem_filter, Finset.mem_univ, true_and,
  satelliteRead_apply]`-style simp, which beta-normalizes).
* **R2** — `exoticPiCharge_ledger`: the calc's step-1 `rfl` and step-2
  `show`-rewrites are pure delta of this file's own defs — a stall means
  a binder-annotation mismatch between def and show; repair by copying
  the def body verbatim.  Step-3 `simp only [Finset.sum_add_distrib]`
  beta-normalizes the split; fallback `rw [Finset.sum_add_distrib]` then
  `rfl`.  Step-5 ends in `omega` (`s.holes * 1 = s.holes`); fallback:
  add `Nat.mul_one` to the simp list and drop `omega`.
* **R3** — `defectSupportCard_eq_zero_iff` (←): `simp at hi` (after
  `rw [h] at hi`) reduces `(0 : HoleCoordinates s) i ≠ 0` to `False` via
  `Pi.zero_apply` (green: GSTOwnerPrimeJetCollision.lean:219).  Fallback:
  `exact hi (Pi.zero_apply i)`.
* **R4** — `defectSupport_iff`: `simp only [dif_pos h]` / `[dif_neg h]`
  (beta-cleaning the dependent then-branch).  Fallback: `rw [dif_pos h]`
  / `rw [dif_neg h]` with `exact`-side defeq (the mul_ne_zero terms are
  defeq to the redex forms).
* **R5** — `Finset.card_pos.mpr ⟨i, …⟩` against `0 < defectSupportCard …`:
  delta of this file's def.  Fallback: `unfold defectSupportCard` first.

Upstream seam: this module rides the incoming kernel verdict of
`GSTExoticDefectOperator` (+ `GSTCardinalDefectTermination`); their
designated repair points (P0-P3 there) are theirs, not this file's. -/

/-! ## Receipts -/

#check @GSTExoticPiFixedPointCharge.satelliteRead_apply
#check @GSTExoticPiFixedPointCharge.piFixedPoints
#check @GSTExoticPiFixedPointCharge.exoticPiCharge
#check @GSTExoticPiFixedPointCharge.defectSupport
#check @GSTExoticPiFixedPointCharge.defectSupportCard
#check @GSTExoticPiFixedPointCharge.piFixed_mem_iff
#check @GSTExoticPiFixedPointCharge.satellite_fixed_iff_ker
#check @GSTExoticPiFixedPointCharge.defectSupport_mem_iff
#check @GSTExoticPiFixedPointCharge.defectSupportCard_eq_zero_iff
#check @GSTExoticPiFixedPointCharge.exoticPiCharge_ledger
#check @GSTExoticPiFixedPointCharge.exoticPiCharge_eq_full_iff
#check @GSTExoticPiFixedPointCharge.exoticPiCharge_lt_iff
#check @GSTExoticPiFixedPointCharge.exoticPiCharge_of_waveIndex_zero
#check @GSTExoticPiFixedPointCharge.defectSupport_iff
#check @GSTExoticPiFixedPointCharge.exoticPiCharge_ledger_on_budget
#check @GSTExoticPiFixedPointCharge.exoticPiCharge_budget_surpass_ternary

#print axioms GSTExoticPiFixedPointCharge.satelliteRead_apply
#print axioms GSTExoticPiFixedPointCharge.piFixed_mem_iff
#print axioms GSTExoticPiFixedPointCharge.satellite_fixed_iff_ker
#print axioms GSTExoticPiFixedPointCharge.defectSupport_mem_iff
#print axioms GSTExoticPiFixedPointCharge.defectSupportCard_eq_zero_iff
#print axioms GSTExoticPiFixedPointCharge.exoticPiCharge_ledger
#print axioms GSTExoticPiFixedPointCharge.exoticPiCharge_eq_full_iff
#print axioms GSTExoticPiFixedPointCharge.exoticPiCharge_lt_iff
#print axioms GSTExoticPiFixedPointCharge.exoticPiCharge_of_waveIndex_zero
#print axioms GSTExoticPiFixedPointCharge.defectSupport_iff
#print axioms GSTExoticPiFixedPointCharge.exoticPiCharge_ledger_on_budget
#print axioms GSTExoticPiFixedPointCharge.exoticPiCharge_budget_surpass_ternary

end GSTExoticPiFixedPointCharge
end -- noncomputable section
