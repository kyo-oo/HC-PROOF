import GSTExoticDefectOperator
import GSTCardinalDefectTermination
import GSTOwnerExoticGluing
import GSTExoticSpaceConstruction
import GSTCarryLawFiniteWorld

/-!
# THE TELESCOPE COMPOSITE REPLACEMENT — R6-B12 (ROUND-5 TASK 3, ROW 5)

`GSTCardinalDefectTermination.defect_telescope_composite` (:218-234) is DEAD
at the owner's site.  Its repair premise `hrepair : ∀ x, x - E x ∈ W` is
REFUTED for δ at the owner's navigation reserve (§2 — the residual carries
the extinguished part; the explicit counterexample witness is the owner's
own `independentHoleBasis` at an extinguished channel), and in the only
regime where the premise survives — every channel active — the conclusion
`W = ⊤` already holds with ZERO telescope input (§3 — the gate is
invertible, the reserve is everything, the nilpotence never enters).
The composite's fifth conjunct is therefore contentless at the owner's
site: either the premise is false or the conclusion is free.  That
refutation, with exact anchors, discharges the W6-E §8 trap seam.

THE REPLACEMENT (§4-§5): the composite through the owner's exotic
gluing — the same first four conjuncts (nilpotence through the
cardinal-wave chain, satellite surjectivity through
`GSTOwnerExoticGluing.surjective_return_of_nilpotent`, satellite
charge-freeness through `satellite_charge_vanishes`, the carry wall
through `GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing`), and
the fifth conjunct `W = ⊤` replaced by the W6-E §5 gluing-residual
decomposition in the EXACT `hglue` shape of
`GSTOwnerExoticGluing.residual_rank_le_interface`: `y - δ y = F y + B (C y)`
with the reserve term `F y := activePart y - δ y` and the boundary term
`B (C y) :=` the extinguished part (the extinguished channel space
`ker (navigationRead)` as the boundary interface).  The composite's own
satellite conjunct then FEEDS the owner's rank law: the residual quotient
of the reserve is bounded by the extinguished channel space (the
replacement of the dead `W = ⊤`), and the residual's quotient class IS the
extinguished part's class (§5) — detection at the composite is consigned
to the extinguished channels.  The site replacement
`defect_telescope_replacement_at_reserve` packs all six conjuncts at δ on
the owner's navigation chart: the composite's four, the decomposition as
the fifth, the rank bound as the sixth.

NAMED INPUTS (consumed as data, discharged nowhere): the label budget data
`n, L, χ` (the producer's surplus output of `GSTCardinalWaveProducer.
label_surplus_sources` + the channel-label chart), exactly the W6-E §3
data, consumed as-is; nothing here asserts any world supplies them.

KERNEL LEDGER: no proof placeholders, no backlogged steps, no new kernel
postulates, no native decision procedures (grep-gated below); the kernel
verdict is CI's (repo law: no local Lean).  Upstream status worth knowing
before the verdict: this module rides the same import cone as the W6-E
drop (`GSTExoticDefectOperator`, landed as a double-registered root at
`0b7a8ab`) — `GSTCardinalDefectTermination` and `GSTCarryLawFiniteWorld`'s
FIRST kernel compile is that cone's verdict, with the `:142` upstream
repair (`exact absurd rfl hj`) already landed.  DESIGNATED CI REPAIR
POINTS are listed at the end of the file.
-/

noncomputable section
namespace GSTTelescopeCompositeReplacement

open GSTCardinalDefectTermination GSTExoticDefectOperator GSTOwnerExoticGluing
  GSTExoticSpaceConstruction GSTCarryLawFiniteWorld GSTNCohomologyV3 GSTNCohomology
open scoped BigOperators

variable (s : GSTNCohomology.NShape) (κ : Fin s.holes → ℚ)

/-! ## §1 The reserve membership law: the reserve is the active support -/

/-- **THE ACTIVE PART IS THE STATE WHEN THE EXTINGUISHED PART VANISHES**:
from the owner's splitting law `activePart + extinguish = id`
(`GSTExoticDefectOperator.activePart_add_extinguish`), `extinguish z = 0`
forces `activePart z = z`. -/
theorem activePart_eq_of_extinguish_eq_zero (z : HoleCoordinates s)
    (hz : extinguish s κ z = 0) : activePart s κ z = z := by
  have h := activePart_add_extinguish s κ z
  rw [hz, add_zero] at h
  exact h

/-- **THE RESERVE IS THE ACTIVE SUPPORT**: a state lies in the owner's
navigation reserve (`GSTExoticDefectOperator.navigationReserve`, the range of
the owner's navigation read `receipt (gateMatrix s κ)`) exactly when its
extinguished part vanishes.  Forward: a navigation read is zero at every
extinguished channel (the owner's pointwise law `navigationRead_apply`).
Backward: the preimage is the owner's `navigationPreimage` inverse read. -/
theorem mem_reserve_iff_extinguish (z : HoleCoordinates s) :
    z ∈ navigationReserve s κ ↔ extinguish s κ z = 0 := by
  constructor
  · intro hz
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp hz
    have hzi : ∀ i, z i = κ i * c i := fun i => by
      rw [← hc, navigationRead_apply]
    funext i
    show (if κ i = 0 then z i else 0) = 0
    rw [hzi i]
    by_cases h : κ i = 0 <;> simp [h]
  · intro hz
    have hza : activePart s κ z = z := activePart_eq_of_extinguish_eq_zero s κ z hz
    rw [← hza]
    exact activePart_mem_navigationReserve s κ z

/-! ## §2 The refutation: `hrepair` is FALSE for δ at the owner's reserve -/

/-- **THE REPAIR PREMISE AT δ READS OFF THE EXTINGUISHED CHANNELS**: the
residual `y - δ y` lies in the owner's reserve exactly when `y` carries
nothing on the extinguished channels — δ's values die in the extinguishing
projection (`defect_mem_navigationReserve`), so the residual's extinguished
part IS `y`'s.  This is the full content of the composite's `hrepair`
premise at the owner's site. -/
theorem residual_mem_reserve_iff (y : HoleCoordinates s) :
    y - defectOperator s κ y ∈ navigationReserve s κ ↔ extinguish s κ y = 0 := by
  have hsub : extinguish s κ (y - defectOperator s κ y) = extinguish s κ y := by
    have h0 : extinguish s κ (defectOperator s κ y) = 0 :=
      (mem_reserve_iff_extinguish s κ (defectOperator s κ y)).mp
        (defect_mem_navigationReserve s κ y)
    rw [map_sub, h0, sub_zero]
  rw [mem_reserve_iff_extinguish, hsub]

/-- The owner's independent hole basis carries the unit value at its own
channel (`GSTNCohomologyV3.independentHoleBasis`, the Kronecker delta). -/
theorem independentHoleBasis_self (i : Fin s.holes) :
    independentHoleBasis s i i = 1 := by
  show (if i = i then (1:ℚ) else 0) = 1
  rw [if_pos rfl]

/-- **THE WITNESS VALUE**: the extinguished part of the owner's independent
hole basis at an extinguished channel `i` carries the unit value there — the
extinguishing projection keeps the channel's own amplitude. -/
theorem extinguish_basis_apply_self (i : Fin s.holes) (hκi : κ i = 0) :
    extinguish s κ (independentHoleBasis s i) i = 1 := by
  show (if κ i = 0 then independentHoleBasis s i i else 0) = 1
  rw [if_pos hκi, independentHoleBasis_self s i]

/-- **THE REPAIR PREMISE IS REFUTED AT THE RESERVE**: one extinguished
channel kills `hrepair : ∀ y, y - δ y ∈ navigationReserve`.  The witness is
the owner's own independent hole basis at that channel: its residual misses
the reserve by exactly its extinguished part, which is the unit value.  This
is the §8 seam of the W6-E notes, discharged. -/
theorem hrepair_refuted_of_extinguished (i : Fin s.holes) (hκi : κ i = 0) :
    ¬ (∀ y, y - defectOperator s κ y ∈ navigationReserve s κ) := by
  intro hrep
  have hbad := hrep (independentHoleBasis s i)
  rw [residual_mem_reserve_iff] at hbad
  have h1 : extinguish s κ (independentHoleBasis s i) i = 0 := congrFun hbad i
  rw [extinguish_basis_apply_self s κ i hκi] at h1
  exact absurd h1 one_ne_zero

/-- **THE RESERVE IS PROPER WHEN A CHANNEL IS EXTINGUISHED**: the owner's
navigation reserve is not the whole chart — the extinguished channels are
lost to the gate, and the owner's basis at such a channel witnesses it.  The
composite's `W = ⊤` conclusion is therefore FALSE at every
partially-extinguished gate. -/
theorem reserve_ne_top_of_extinguished (i : Fin s.holes) (hκi : κ i = 0) :
    navigationReserve s κ ≠ ⊤ := by
  intro htop
  have hmem : independentHoleBasis s i ∈ navigationReserve s κ := by
    rw [htop]
    exact Submodule.mem_top
  have h1 : extinguish s κ (independentHoleBasis s i) i = 0 :=
    congrFun ((mem_reserve_iff_extinguish s κ _).mp hmem) i
  rw [extinguish_basis_apply_self s κ i hκi] at h1
  exact absurd h1 one_ne_zero

/-! ## §3 The trap is total: `hrepair` ⟺ every channel active -/

/-- **THE GATE IS INVERTIBLE WHEN EVERY CHANNEL IS ACTIVE**: the owner's
navigation read is surjective — the inverse read is the owner's
`navigationPreimage` (rescale by the inverse navigation constants), the
twin of the W6-E `activePart_mem_navigationReserve` proof. -/
theorem navigationRead_surjective_of_all_active
    (hall : ∀ i : Fin s.holes, κ i ≠ 0) :
    Function.Surjective (navigationRead s κ) := by
  intro z
  refine ⟨navigationPreimage s κ z, ?_⟩
  funext i
  rw [navigationRead_apply]
  show κ i * (if κ i = 0 then 0 else (κ i)⁻¹ * z i) = z i
  rw [if_neg (hall i), ← mul_assoc, mul_inv_cancel₀ (hall i), one_mul]

/-- **THE RESERVE IS EVERYTHING WHEN EVERY CHANNEL IS ACTIVE**: an all-active
gate has range ⊤ — no telescope, no nilpotence, no composite needed. -/
theorem reserve_eq_top_of_all_active (hall : ∀ i : Fin s.holes, κ i ≠ 0) :
    navigationReserve s κ = ⊤ := by
  unfold navigationReserve
  rw [LinearMap.range_eq_top]
  exact navigationRead_surjective_of_all_active s κ hall

/-- **THE COMPOSITE'S PREMISE IS THE ALL-ACTIVE CONDITION**: `hrepair` for δ
at the owner's reserve holds exactly when every channel is active — §2's
refutation is the only obstruction. -/
theorem hrepair_iff_all_active :
    (∀ y, y - defectOperator s κ y ∈ navigationReserve s κ) ↔
      ∀ i : Fin s.holes, κ i ≠ 0 := by
  constructor
  · intro hrep i
    by_contra h0
    have hκi : κ i = 0 := by
      exact h0
    exact hrepair_refuted_of_extinguished s κ i hκi hrep
  · intro hall y
    rw [reserve_eq_top_of_all_active s κ hall]
    exact Submodule.mem_top

/-- **THE TRAP IS TOTAL**: at the owner's site, the original composite's
repair premise ALREADY FORCES its conclusion — `W = ⊤` holds with ZERO
telescope input whenever `hrepair` holds.  The fifth conjunct of
`GSTCardinalDefectTermination.defect_telescope_composite` carries no content
at the owner's navigation reserve: either the premise is refuted (§2) or the
conclusion is free (§3, this theorem). -/
theorem hrepair_forces_reserve_top
    (h : ∀ y, y - defectOperator s κ y ∈ navigationReserve s κ) :
    navigationReserve s κ = ⊤ :=
  reserve_eq_top_of_all_active s κ ((hrepair_iff_all_active s κ).mp h)

/-- **THE SITE DICHOTOMY (the composite's fifth conjunct is decided)**: at
the owner's navigation reserve, either every channel is active — the reserve
is everything, the telescope unneeded for that — or some channel is
extinguished — `hrepair` is refuted AND the reserve is proper.  The original
composite never fires with content at the owner's site. -/
theorem reserve_site_dichotomy :
    ((∀ i : Fin s.holes, κ i ≠ 0) ∧ navigationReserve s κ = ⊤) ∨
    ((∃ i : Fin s.holes, κ i = 0) ∧ navigationReserve s κ ≠ ⊤ ∧
      ¬ (∀ y, y - defectOperator s κ y ∈ navigationReserve s κ)) := by
  by_cases hex : ∃ i : Fin s.holes, κ i = 0
  · obtain ⟨i, hi⟩ := hex
    exact Or.inr ⟨⟨i, hi⟩, reserve_ne_top_of_extinguished s κ i hi,
      hrepair_refuted_of_extinguished s κ i hi⟩
  · have hall : ∀ i : Fin s.holes, κ i ≠ 0 := by
      intro i
      by_contra h0
      have hκi : κ i = 0 := by
        by_contra hκ
        exact h0 hκ
      exact hex ⟨i, hκi⟩
    exact Or.inl ⟨hall, reserve_eq_top_of_all_active s κ hall⟩

/-! ## §4 The replacement: the telescope through the owner's exotic gluing -/

/-- **THE REPLACEMENT LAW (abstract)**: `GSTCardinalDefectTermination.
defect_telescope_composite` with the dead premise
`hrepair : ∀ x, x - E x ∈ W` replaced by the owner's gluing decomposition
`hglue : ∀ y, y - E y = F y + B (C y)` with the reserve field
`hF : ∀ y, F y ∈ W` — the EXACT interface of
`GSTOwnerExoticGluing.residual_rank_le_interface`.  The first four conjuncts
are the composite's own (nilpotence through the cardinal-wave chain,
satellite surjectivity through the owner's nilpotent telescope, satellite
charge-freeness, the carry wall); the fifth `W = ⊤` is replaced by the
decomposition itself, and the owner's rank law falls out as the sixth: the
residual quotient of the reserve is bounded by the boundary interface. -/
theorem telescope_composite_gluing {B : Type*} [AddCommGroup B] [Module ℚ B]
    (D : CardinalWaveDefect B) (hbound : ∃ N, ∀ x, D.waveIndex x ≤ N)
    (W : Submodule ℚ B) (F : B →ₗ[ℚ] B)
    {K : Type*} [AddCommGroup K] [Module ℚ K] [FiniteDimensional ℚ K]
    (Bd : K →ₗ[ℚ] B) (C : B →ₗ[ℚ] K)
    (hF : ∀ y, F y ∈ W) (hglue : ∀ y, y - D.defect y = F y + Bd (C y))
    {T : Type*} [AddCommGroup T] (delta : B →+ T)
    (hcarry : ∀ b, delta (D.defect b) = delta b) :
    IsNilpotent D.defect ∧
      Function.Surjective (satelliteRead D.defect) ∧
      (∀ b, delta (satelliteRead D.defect b) = 0) ∧
      delta = 0 ∧
      (∀ y, y - D.defect y = F y + Bd (C y)) ∧
      Module.finrank ℚ (B ⧸ W) ≤ Module.finrank ℚ K := by
  have hn : IsNilpotent D.defect := defect_nilpotent_of_bounded_index D hbound
  exact ⟨hn,
    satellite_sources D.defect hn,
    satellite_charge_vanishes D.defect delta hcarry,
    GSTCarryLawFiniteWorld.nilpotent_carry_forces_vanishing delta D.defect hn hcarry,
    hglue,
    GSTOwnerExoticGluing.residual_rank_le_interface W F D.defect Bd C hF hglue
      (satellite_sources D.defect hn)⟩

/-- **THE SITE COMPOSITE**: the exact replacement of
`GSTCardinalDefectTermination.defect_telescope_composite` for δ at the
owner's navigation reserve.  The first four conjuncts are the composite's
own (nilpotence through the cardinal-wave chain, satellite surjectivity
through the owner's telescope, satellite charge-freeness, the carry wall —
all consumed from the W6-E drop); the fifth conjunct `W = ⊤` — unreachable
at the reserve (§1-§3) — is replaced by the §5 gluing-residual
decomposition: `y - δ y = F y + B (C y)` with the reserve term
`F y := activePart y - δ y` and the boundary term `B (C y) :=` the
extinguished part, the owner's `hglue` shape
(`GSTOwnerExoticGluing.residual_rank_le_interface`). -/
theorem defect_telescope_composite_honest (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3))
    (χ : Fin s.holes ≃ {x // x ∈ L})
    {T : Type*} [AddCommGroup T] (delta : HoleCoordinates s →+ T)
    (hcarry : ∀ b, delta (defectOperator s κ b) = delta b) :
    IsNilpotent (defectOperator s κ) ∧
      Function.Surjective (satelliteRead (defectOperator s κ)) ∧
      (∀ b, delta (satelliteRead (defectOperator s κ) b) = 0) ∧
      delta = 0 ∧
      (∀ y, y - defectOperator s κ y =
        (activePart s κ y - defectOperator s κ y) +
          ((LinearMap.ker (navigationRead s κ)).subtype
            (LinearMap.codRestrict (LinearMap.ker (navigationRead s κ))
              (extinguish s κ) (extinguish_mem_ker s κ) y))) :=
  ⟨defect_nilpotent s κ n L χ,
    defect_satellite_sources s κ n L χ,
    satellite_charge_vanishes (defectOperator s κ) delta hcarry,
    defect_charges_vanish s κ n L χ delta hcarry,
    fun y => defect_gluing s κ y⟩

/-- **THE REPLACEMENT AT THE RESERVE (the kill theorem)**: the §5
decomposition AS the composite's replacement, all six conjuncts at δ on the
owner's navigation chart.  The first four conjuncts are the composite's own;
the fifth is the decomposition's exact sequence — the gluing residual
decomposes as the reserve term `activePart y - δ y` plus the extinguished
part read through the boundary interface `ker (navigationRead)`; the sixth
is the extinguishing projection's rank bound on the defect residual — the
composite's own satellite conjunct is the return input of
`GSTOwnerExoticGluing.residual_rank_le_interface`, so the telescope
COMPRESSES the reserve's defect into the extinguished channel space instead
of totalizing the reserve.  The two `FiniteDimensional` binders are
instance arguments (hole coordinates are a finite pi over ℚ; a submodule of
a finite-dimensional space is finite-dimensional) — the W6-E P3 discipline. -/
theorem defect_telescope_replacement_at_reserve
    [FiniteDimensional ℚ (HoleCoordinates s)]
    [FiniteDimensional ℚ ↥(LinearMap.ker (navigationRead s κ))]
    (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3)) (χ : Fin s.holes ≃ {x // x ∈ L})
    {T : Type*} [AddCommGroup T] (delta : HoleCoordinates s →+ T)
    (hcarry : ∀ b, delta (defectOperator s κ b) = delta b) :
    IsNilpotent (defectOperator s κ) ∧
      Function.Surjective (satelliteRead (defectOperator s κ)) ∧
      (∀ b, delta (satelliteRead (defectOperator s κ) b) = 0) ∧
      delta = 0 ∧
      (∀ y, y - defectOperator s κ y =
        (activePart s κ y - defectOperator s κ y) +
          ((LinearMap.ker (navigationRead s κ)).subtype
            (LinearMap.codRestrict (LinearMap.ker (navigationRead s κ))
              (extinguish s κ) (extinguish_mem_ker s κ) y))) ∧
      Module.finrank ℚ (HoleCoordinates s ⧸ navigationReserve s κ) ≤
        Module.finrank ℚ ↥(LinearMap.ker (navigationRead s κ)) := by
  obtain ⟨hnil, hsat, hfree, hvan, hglue⟩ :=
    defect_telescope_composite_honest s κ n L χ delta hcarry
  have hrank : Module.finrank ℚ (HoleCoordinates s ⧸ navigationReserve s κ) ≤
      Module.finrank ℚ ↥(LinearMap.ker (navigationRead s κ)) :=
    GSTOwnerExoticGluing.residual_rank_le_interface
      (navigationReserve s κ) ((activePart s κ) - (defectOperator s κ))
      (defectOperator s κ)
      ((LinearMap.ker (navigationRead s κ)).subtype)
      (LinearMap.codRestrict (LinearMap.ker (navigationRead s κ))
        (extinguish s κ) (extinguish_mem_ker s κ))
      (defect_gluing_F s κ) (defect_gluing s κ) hsat
  exact ⟨hnil, hsat, hfree, hvan, hglue, hrank⟩

/-! ## §5 The composite feeds the owner's rank law -/

/-- **THE COMPOSITE'S RANK LAW THROUGH THE OWNER'S EXOTIC GLUING**: the
site composite's own satellite conjunct is the return input of
`GSTOwnerExoticGluing.residual_rank_le_interface` — the residual quotient of
the owner's reserve is bounded by the extinguished channel space
`ker (navigationRead)`.  This is the replacement of the dead `W = ⊤`: the
telescope does NOT totalize the reserve, it compresses its defect into the
boundary interface.  NOTE the `F` field: the interface's reserve-term map is
`(activePart s κ) - (defectOperator s κ)` — the pointwise difference
`activePart y - δ y` of `defect_gluing_F` / `defect_gluing` — NOT `activePart`
alone (the W6-E landing's `defect_residual_rank_le_extinguished` passes the
bare `activePart` there and dies at elaboration; see the P0 note below).  The
two `FiniteDimensional` binders are instance arguments (hole coordinates
are a finite pi over ℚ; a submodule of a finite-dimensional space is
finite-dimensional) — the W6-E P3 discipline: nothing else in this module
depends on this theorem. -/
theorem defect_telescope_rank_le_extinguished
    [FiniteDimensional ℚ (HoleCoordinates s)]
    [FiniteDimensional ℚ ↥(LinearMap.ker (navigationRead s κ))]
    (n : ℕ) (L : Finset (Fin (n + 1) → ZMod 3)) (χ : Fin s.holes ≃ {x // x ∈ L})
    {T : Type*} [AddCommGroup T] (delta : HoleCoordinates s →+ T)
    (hcarry : ∀ b, delta (defectOperator s κ b) = delta b) :
    Module.finrank ℚ (HoleCoordinates s ⧸ navigationReserve s κ) ≤
      Module.finrank ℚ ↥(LinearMap.ker (navigationRead s κ)) := by
  obtain ⟨_, hsat, _, _, _⟩ :=
    defect_telescope_composite_honest s κ n L χ delta hcarry
  exact GSTOwnerExoticGluing.residual_rank_le_interface
    (navigationReserve s κ) ((activePart s κ) - (defectOperator s κ))
    (defectOperator s κ)
    ((LinearMap.ker (navigationRead s κ)).subtype)
    (LinearMap.codRestrict (LinearMap.ker (navigationRead s κ))
      (extinguish s κ) (extinguish_mem_ker s κ))
    (defect_gluing_F s κ) (defect_gluing s κ) hsat

/-- **THE RESIDUAL QUOTIENT READS THROUGH THE BOUNDARY**: the exact content
of the dead `hrepair` — the class of the residual `y - δ y` in the reserve's
quotient IS the class of its extinguished part (the reserve term dies in the
quotient, `defect_gluing_F`).  Detection at the composite is consigned to
the extinguished channels, exactly as the §5 decomposition says. -/
theorem residual_quotient_eq_boundary (y : HoleCoordinates s) :
    (navigationReserve s κ).mkQ
        ((LinearMap.ker (navigationRead s κ)).subtype
          (LinearMap.codRestrict (LinearMap.ker (navigationRead s κ))
            (extinguish s κ) (extinguish_mem_ker s κ) y)) =
      (navigationReserve s κ).mkQ (y - defectOperator s κ y) := by
  have hzero : (navigationReserve s κ).mkQ (activePart s κ y - defectOperator s κ y) = 0 :=
    (Submodule.Quotient.mk_eq_zero (navigationReserve s κ)).mpr (defect_gluing_F s κ y)
  rw [defect_gluing s κ y, map_add, hzero, zero_add]
  <;> rfl

/-! ## Designated CI repair points (kernel verdict is CI's; no local Lean by repo law)

* **P0 (UPSTREAM, not this file)** — `GSTExoticDefectOperator.lean:395`
  (the W6-E drop, byte-identical at HEAD `0b7a8ab`):
  `defect_residual_rank_le_extinguished` passes the bare
  `(activePart s κ)` as the `F` argument of
  `GSTOwnerExoticGluing.residual_rank_le_interface` (:47-52) while supplying
  `defect_gluing_F` (`activePart y - δ y ∈ W`) as `hF` and `defect_gluing`
  (`y - δ y = (activePart y - δ y) + boundary`) as `hglue`: the expected
  types are `∀ y, activePart y ∈ W` and `y - δ y = activePart y + boundary` —
  NOT definitionally the given ones.  The application dies at elaboration —
  the W6-E R4 receipt 'the owner's rank theorem FIRED' reds there on the next
  verdict.  ONE-LINE UPSTREAM REPAIR: at `:395`, replace
  `(activePart s κ)` by `((activePart s κ) - (defectOperator s κ))` —
  statement frozen, `hF`/`hglue`/`hreturn` args unchanged, the defeq
  `((activePart - δ) y) ≡ activePart y - δ y` is the `LinearMap.sub` unfold
  (the corpus's own `LinearMap.sub_apply` idiom, kernel-green at
  `GSTClassicalHodgeKernelStableOperatorAlgebra.lean:80`).  This module's
  `defect_telescope_replacement_at_reserve` and
  `defect_telescope_rank_le_extinguished` make the CORRECT pass — they red
  with the cone until the upstream line is fixed, then green unchanged.
  The same verdict compiles `GSTCardinalDefectTermination` and
  `GSTCarryLawFiniteWorld` for the first time (the `:142` repair
  `exact absurd rfl hj` already landed); a red there needs no edit here.
* **P1** — the defeq `show` unfolds of `extinguish` / `activePart` /
  `independentHoleBasis` applications (`independentHoleBasis_self`,
  `extinguish_basis_apply_self`, `mem_reserve_iff_extinguish`,
  `navigationRead_surjective_of_all_active`; `HoleCoordinates` is an
  `abbrev`, so the unfolds run at reducible transparency).  Fallback: the
  corpus's own `simp only [extinguish, activePart, navigationPreimage,
  independentHoleBasis, LinearMap.coe_mk, AddHom.coe_mk]` idiom (W6-E header
  P1, `waves/GSTNCohomologyV3.lean:472`).
* **P2** — the ite rewrites (`rw [if_pos hκi]`, `rw [if_pos rfl]`,
  `rw [if_neg (hall i)]`; `hall i : κ i ≠ 0` elaborates at the `¬c` slot of
  `if_neg` by the `Ne` reducible unfold).  Fallback: `simp [hκi]` /
  `simp [independentHoleBasis]` (the corpus's own idiom,
  `waves/GSTNCohomologyV3.lean:467-473`).
* **P3** — `rw [residual_mem_reserve_iff] at hbad` /
  `rw [mem_reserve_iff_extinguish]` (Iff-rewrites) and the `congrFun`
  ascriptions onto `(0 : HoleCoordinates s) i` — the ascribed `0 : ℚ` is
  the `abbrev` + `Pi.zero` beta-defeq.  Fallback: `DFunLike.congr_fun` in
  place of `congrFun`, or funext-shaped
  `have h : ∀ i, ... := funext hbad` re-derivations.
* **P4** — `telescope_composite_gluing` passes `D.defect : Module.End ℚ B`
  where `B →ₗ[ℚ] B` is expected — the EXACT pattern of
  `GSTCardinalDefectTermination.defect_telescope_composite`'s own body
  (:227-233, never yet kernel-checked).  If the elaborator balks, the repair
  is a type ascription `(D.defect : B →ₗ[ℚ] B)` (upcast in the `exact`), or
  `show` the anonymous constructor componentwise.
* **P5** — `defect_telescope_replacement_at_reserve` /
  `defect_telescope_rank_le_extinguished`: the two instance binders
  (the W6-E P3 discipline).  If instance synthesis for
  `↥(LinearMap.ker …)` is wanted instead, drop the second binder; if the
  submodule finite-dimensionality instance is absent at the pin, DELETE the
  theorems — §1-§4 and `residual_quotient_eq_boundary` do not depend on
  them.  If the defeq `((activePart - δ) y) ≡ activePart y - δ y` stalls at
  the `hF`/`hglue` slots, route through `LinearMap.sub_apply`: pass
  `(fun y => by rw [LinearMap.sub_apply]; exact defect_gluing_F s κ y)` and
  `(fun y => by rw [LinearMap.sub_apply]; exact defect_gluing s κ y)`.
* **P6** — `reserve_eq_top_of_all_active`: `unfold navigationReserve` +
  `rw [LinearMap.range_eq_top]`.  Fallback:
  `exact (LinearMap.range_eq_top.mpr (navigationRead_surjective_of_all_active s κ hall))`
  with a `show LinearMap.range (navigationRead s κ) = ⊤` spelling.
* **P7** — the `by_contra` dance in `hrepair_iff_all_active` /
  `reserve_site_dichotomy`.  Fallback: `push_neg` +
  `not_not` (both corpus-pinned: `GSTOwnerDefectAmplification.lean:177`,
  `GSTClassicalHodgeLimitlessFailureOrbit.lean:56`).
-/

/-! ## Receipts -/

#check @GSTTelescopeCompositeReplacement.activePart_eq_of_extinguish_eq_zero
#check @GSTTelescopeCompositeReplacement.mem_reserve_iff_extinguish
#check @GSTTelescopeCompositeReplacement.residual_mem_reserve_iff
#check @GSTTelescopeCompositeReplacement.independentHoleBasis_self
#check @GSTTelescopeCompositeReplacement.extinguish_basis_apply_self
#check @GSTTelescopeCompositeReplacement.hrepair_refuted_of_extinguished
#check @GSTTelescopeCompositeReplacement.reserve_ne_top_of_extinguished
#check @GSTTelescopeCompositeReplacement.navigationRead_surjective_of_all_active
#check @GSTTelescopeCompositeReplacement.reserve_eq_top_of_all_active
#check @GSTTelescopeCompositeReplacement.hrepair_iff_all_active
#check @GSTTelescopeCompositeReplacement.hrepair_forces_reserve_top
#check @GSTTelescopeCompositeReplacement.reserve_site_dichotomy
#check @GSTTelescopeCompositeReplacement.telescope_composite_gluing
#check @GSTTelescopeCompositeReplacement.defect_telescope_composite_honest
#check @GSTTelescopeCompositeReplacement.defect_telescope_replacement_at_reserve
#check @GSTTelescopeCompositeReplacement.defect_telescope_rank_le_extinguished
#check @GSTTelescopeCompositeReplacement.residual_quotient_eq_boundary

#print axioms GSTTelescopeCompositeReplacement.activePart_eq_of_extinguish_eq_zero
#print axioms GSTTelescopeCompositeReplacement.mem_reserve_iff_extinguish
#print axioms GSTTelescopeCompositeReplacement.residual_mem_reserve_iff
#print axioms GSTTelescopeCompositeReplacement.independentHoleBasis_self
#print axioms GSTTelescopeCompositeReplacement.extinguish_basis_apply_self
#print axioms GSTTelescopeCompositeReplacement.hrepair_refuted_of_extinguished
#print axioms GSTTelescopeCompositeReplacement.reserve_ne_top_of_extinguished
#print axioms GSTTelescopeCompositeReplacement.navigationRead_surjective_of_all_active
#print axioms GSTTelescopeCompositeReplacement.reserve_eq_top_of_all_active
#print axioms GSTTelescopeCompositeReplacement.hrepair_iff_all_active
#print axioms GSTTelescopeCompositeReplacement.hrepair_forces_reserve_top
#print axioms GSTTelescopeCompositeReplacement.reserve_site_dichotomy
#print axioms GSTTelescopeCompositeReplacement.telescope_composite_gluing
#print axioms GSTTelescopeCompositeReplacement.defect_telescope_composite_honest
#print axioms GSTTelescopeCompositeReplacement.defect_telescope_replacement_at_reserve
#print axioms GSTTelescopeCompositeReplacement.defect_telescope_rank_le_extinguished
#print axioms GSTTelescopeCompositeReplacement.residual_quotient_eq_boundary

end GSTTelescopeCompositeReplacement
end -- noncomputable section
