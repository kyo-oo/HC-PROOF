import GSTSevenAxisExoticComposition
import GSTUniversalGenuineClosure
import GSTCanonicalGenuineFamily
import GSTCardinalTernaryCapacity
import GSTHilbertFamilyReturn
import GSTClassicalHodgeFiberedCosmology
import GSTArbitraryWorldExactness
import GSTCanonicalSevenAxisBridge
import GSTNativeCodimensionCyclePresentation

/-!
# G6-9 — THE SEVEN-AXIS BRIDGE AT THE RECORD'S LIVE CHARTS

`GSTSevenAxisExoticComposition` (R6-S2, the unhinged composite
`SevenAxisExotic V p ell`) instantiated at THE RECORD'S LIVE CHARTS: the
live capacity configuration of the canonical family of the G0 input record
(`LiveCapacityChart V (canonicalGenuineFamilyOf inp V) p`,
`GSTUniversalGenuineClosure.lean:194-209` — the C-2 world data), with the
DIMENSIONLESS GRAPH COORDINATES as the chart algebra.

* §1 THE WINDOW IDENTIFICATION: the live chart's basis index window
  `Fin (n + 1)` IS the composite's exotic depth fiber `ExoticPi (n + 1)`
  (the composition module's `abbrev ExoticPi d := Fin d`,
  `GSTSevenAxisExoticComposition.lean:48` — definitional, `rfl`).  The chart
  coordinate read `chartCoordinates b x : ExoticPi (n + 1) → ℚ` — `b.coord`
  of the live chart's own fiber basis, read against the class `x` — IS an
  exotic amplitude field on the composite's window: the exotic lane of the
  composite at a live chart is the CHART'S OWN COORDINATE WINDOW.
* §2 THE COMPOSITE AT THE LIVE CHART (`liveCompositeOf`): at the live
  chart's window and coordinate fiber, with the record's amplitude layer
  (the mod-`ell` lattice read `red` rides verbatim, §5), all-active
  navigation (the all-on law `navigationGatedHoles_one`), and the
  dimensionless graph coordinates — `digit := (amplitude c).val % 3` IS the
  owner's `digit3` AT STAGE ZERO (`digit3 R 0 = R % 3`,
  `GSTCanonicalSevenAxisBridge.lean:22` — receipt `live_digit_eq_digit3`),
  the carry channel null (`carry4` range law `q < 4`,
  `vertex_carry_lt_four`, :99).  THE DIMENSIONLESS LAW AT THE CHART
  (`live_digit_dimensionless`): the digit coordinates are a function of the
  amplitude layer ALONE — two live composites at different windows with
  different chart-coordinate fibers and equal amplitudes have EQUAL digits
  (the composition module's `digit_of_amplitude_eq`, :116-119).
* §3 THE LABEL POPULATION AS DIGIT FIELDS: every recurrent ternary label of
  the C-2(ii) world data (`recurrentLabels J.negligible b U`,
  `GSTCardinalTernaryCapacity.lean:135-138` — the population behind the
  capacity conjunct `3 ^ n < |labels|`) is a dimensionless digit field ON
  THE COMPOSITE'S WINDOW (`labelDigitField`), each channel obeying the
  seven-axis digit range law (`< 3`, the `vertex_digit_lt_three` shape).
* §4 THE CARRY BUDGET SWALLOWS THE LABEL POPULATION (the minted law,
  law-synthesis of the C-2 capacity world data with the seven-axis
  nilpotence measure): the whole recurrent-label population of ANY world
  system over the record's chart sits STRICTLY below the composite's carry
  budget at the chart's depth — `|labels| ≤ 3 ^ (n+1) < 4 ^ (n+1) =
  carryBudget (n + 1) 0` (`carryBudget`, `GSTSevenAxisExoticComposition.lean:229`,
  the `4 ^ depth` measure built from `vertex_carry_lt_four`'s `q < 4`).  The
  ternary-digit/carry-channel BASE CHANGE (3 → 4) is the bridge's alien
  heart: the digit window's population dies inside the carry budget.
* §5 THE DEFECT AT THE CHART: the telescope's digit-shift defect
  `digitShiftDefect (n + 1)` acts on the chart's coordinate window; it is
  nilpotent at the carry budget (`defect_digit_shift_nilpotent`, :315), the
  composite's budget-bounded iterate annihilates the exotic lane
  (`exotic_defect_budget_exhausts`, :382), the satellite read has sources
  (`satellite_of_digit_shift`, :332 — the owner's telescope
  `satellite_sources`, `GSTExoticSpaceConstruction.lean:22-24`), and the
  record's integral lattice read lands in the composite's exotic image
  (`live_red_lands` — the round-5 square `red_lands_in_composite_image`,
  :189-194, at the LIVE chart).
* §6 THE PACKAGED HEADLINE (`sevenAxisAtRecord`): from the live capacity
  configuration of the record's family, the composite at the chart's own
  window/basis with the seed basis vector's coordinate fiber, the digit3
  chart-algebra receipt, and the chart's own world system's budget
  domination — one constructor, no gate restated.

NOT CLAIMED (the module's ledger): the seven-axis regeneration law
(`canonical_cell_exact`) is NOT imposed at the record's chart — it needs the
energy polarization of the carrier index (G6-8's front), and imposing it
would pin the carry, killing the landed carry-freedom; no Hodge or
cycle-class compatibility is claimed for the composite's shadow at the
chart; the C-2 return law and fold-supply conjuncts are consumed as the
chart's own data, never re-proved here; the composite's digit coordinates
carry no chart-Hodge content.

KERNEL LEDGER: no proof placeholders, no backlogged steps, no new kernel
postulates, no native decision procedures (grep-gated by the receipts
below).  CI-only law: the kernel verdict is CI's; the designated repair
points are listed at the file's end.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTNativeCodimensionCyclePresentation
open GSTCanonicalGenuineFamily
open GSTClassicalHodgeFiberedCosmology
open GSTHilbertFamilyReturn
open GSTCardinalTernaryCapacity
open GSTUniversalGenuineClosure
open GSTGeometricTargetSpace
open GSTSevenAxisExoticComposition
open GSTCanonicalSevenAxisBridge

namespace GSTSevenAxisAtRecord

/-! ## §1 The window identification: the chart's basis index IS the exotic fiber -/

/-- **THE WINDOW RECEIPT** (definitional): the live chart's coordinate window
`Fin (n + 1)` is the composite's exotic depth fiber `ExoticPi (n + 1)`
(the composition module's `abbrev ExoticPi d := Fin d`,
`GSTSevenAxisExoticComposition.lean:48`). -/
theorem live_window_defeq (n : ℕ) : ExoticPi (n + 1) = Fin (n + 1) :=
  rfl

/-- **THE CHART COORDINATE READ**: the `j`-th basis coordinate of the class
`x` against the live chart's own fiber basis `b` — an exotic amplitude field
on the composite's window (§1's identification).  The chart's coordinate
algebra, read as a member of the exotic lane. -/
def chartCoordinates {W : Type*} [AddCommGroup W] [Module ℚ W] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℚ W) (x : W) : ExoticPi (n + 1) → ℚ :=
  fun j => b.coord j x

/-- **THE CHART ALGEBRA IS LINEAR**: the coordinate read of a sum is the sum
of the reads — the chart algebra's additive structure through the basis. -/
theorem chartCoordinates_add {W : Type*} [AddCommGroup W] [Module ℚ W] {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℚ W) (x y : W) :
    chartCoordinates b (x + y) = chartCoordinates b x + chartCoordinates b y := by
  funext i
  show b.coord i (x + y) = b.coord i x + b.coord i y
  exact map_add _ _ _

/-- **THE KRONECKER DELTA OF THE CHART ALGEBRA**: the coordinate read of the
`j`-th basis vector is the unit digit field — the C-2(ii) unit-digit
witness shape at the record's chart (the corpus's own `hdual`,
`GSTCardinalTernaryGeometryReturn.lean:89-91`, proof term verbatim). -/
theorem chartCoordinates_basis (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (i j : Fin (n + 1)) :
    chartCoordinates b (b j) i = if i = j then 1 else 0 := by
  show b.coord i (b j) = if i = j then 1 else 0
  simp [Module.Basis.coord, Finsupp.single_apply, eq_comm]

/-! ## §2 The composite at the live chart -/

/-- **THE COMPOSITE AT THE LIVE CHART**: the seven-axis exotic composite at
the record's world `V`, weight `p`, modulus `ell`, built AT THE LIVE CHART'S
coordinate window (`depth := n + 1`, the basis-index window of §1) with the
chart's coordinate read of the class `x` as the exotic fiber, all-active
navigation (the all-on gate law `navigationGatedHoles_one`,
`GSTNCohomologyV3.lean:488-492`), the amplitude layer `α` (the record's
lattice read rides verbatim, §5), the dimensionless graph coordinates
(digit := the stage-zero `digit3` of the amplitude, carry := the null
channel).  Fields and laws mirror the composition module's own
`compositeEnrich` (`GSTSevenAxisExoticComposition.lean:172-182`) — at the
live chart's window and coordinate fiber instead of the depth-zero fiber. -/
def liveCompositeOf (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) (n : ℕ)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)
    (α : CodimensionPoint V.X p →₀ ZMod ell) :
    SevenAxisExotic V p ell where
  depth := n + 1
  exotic := chartCoordinates b x
  nav := fun _ => 1
  digit := fun c => (α c).val % 3
  carry := fun _ => 0
  amplitude := α
  hnav := fun c h => absurd h one_ne_zero_rat
  hdiv := fun c => rfl
  hcarry := fun c => GSTGeometricTargetSpace.zero_lt_four

/-- Field receipt: the live composite lives at the chart's window depth. -/
theorem liveCompositeOf_depth (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) (n : ℕ)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)
    (α : CodimensionPoint V.X p →₀ ZMod ell) :
    (liveCompositeOf inp V p ell n b x α).depth = n + 1 :=
  rfl

/-- Field receipt: the live composite's exotic fiber IS the chart's
coordinate read of the class. -/
theorem liveCompositeOf_exotic (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) (n : ℕ)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)
    (α : CodimensionPoint V.X p →₀ ZMod ell) :
    (liveCompositeOf inp V p ell n b x α).exotic = chartCoordinates b x :=
  rfl

/-- Field receipt: the live composite's amplitude layer is the given read. -/
theorem liveCompositeOf_amplitude (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) (n : ℕ)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)
    (α : CodimensionPoint V.X p →₀ ZMod ell) :
    (liveCompositeOf inp V p ell n b x α).amplitude = α :=
  rfl

/-- **THE DIGIT RANGE LAW AT THE LIVE CHART** (the composite's own
`digit_lt_three`, `GSTSevenAxisExoticComposition.lean:86-90`, fired at the
live composite). -/
theorem live_digit_lt_three (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) (n : ℕ)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)
    (α : CodimensionPoint V.X p →₀ ZMod ell)
    (c : CodimensionPoint V.X p) :
    (liveCompositeOf inp V p ell n b x α).digit c < 3 :=
  GSTSevenAxisExoticComposition.digit_lt_three _ c

/-- **THE CARRY RANGE LAW AT THE LIVE CHART** (the seven-axis wall
`vertex_carry_lt_four`, `GSTCanonicalSevenAxisBridge.lean:99` — the composite
carries the null carry channel `0 < 4`). -/
theorem live_carry_lt_four (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) (n : ℕ)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)
    (α : CodimensionPoint V.X p →₀ ZMod ell)
    (c : CodimensionPoint V.X p) :
    (liveCompositeOf inp V p ell n b x α).carry c < 4 :=
  GSTGeometricTargetSpace.zero_lt_four

/-- **THE CHART-ALGEBRA RECEIPT**: the live composite's digit coordinate at
a carrier IS the owner's `digit3` at stage zero of the amplitude — the
dimensionless graph coordinate AS the chart algebra (`digit3 R 0 = R % 3`,
`GSTCanonicalSevenAxisBridge.lean:22`).  The division law of the composite
(`hdiv`, `GSTSevenAxisExoticComposition.lean:107-110`) and the stage-zero
digit are the SAME coordinate. -/
theorem live_digit_eq_digit3 (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) (n : ℕ)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)
    (α : CodimensionPoint V.X p →₀ ZMod ell)
    (c : CodimensionPoint V.X p) :
    (liveCompositeOf inp V p ell n b x α).digit c
      = digit3 ((α c).val) 0 := by
  show (α c).val % 3 = (α c).val / 3 ^ 0 % 3
  rw [Nat.pow_zero, Nat.div_one]

/-- **THE DIMENSIONLESS LAW AT THE RECORD'S LIVE CHART**: the digit
coordinates are a function of the amplitude layer ALONE — two live
composites at DIFFERENT windows `n + 1` and `m + 1`, with different
chart-coordinate fibers (`x` vs `y`), have equal digits at every carrier
whenever their amplitudes agree (the composition module's
`digit_of_amplitude_eq`, `GSTSevenAxisExoticComposition.lean:116-119`).
The digit window carries no independent depth dimension: the graph
coordinates are the chart algebra, not a second geometry. -/
theorem live_digit_dimensionless (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) (n m : ℕ)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (b' : Module.Basis (Fin (m + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (x y : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)
    (α : CodimensionPoint V.X p →₀ ZMod ell)
    (c : CodimensionPoint V.X p) :
    (liveCompositeOf inp V p ell n b x α).digit c
      = (liveCompositeOf inp V p ell m b' y α).digit c :=
  GSTSevenAxisExoticComposition.digit_of_amplitude_eq _ _ rfl c

/-! ## §3 The label population as digit fields on the window -/

/-- **THE LABEL DIGIT FIELD**: every recurrent ternary label of the C-2(ii)
world data (`recurrentLabels J.negligible b U`, the population behind the
capacity conjunct) is a dimensionless digit field ON THE COMPOSITE'S WINDOW
`ExoticPi (n + 1)` — the label's `j`-th ternary digit, the digit3 shape of
the chart's own label algebra. -/
def labelDigitField {n : ℕ} (v : Fin (n + 1) → ZMod 3) (j : ExoticPi (n + 1)) : ℕ :=
  (v j).val % 3

/-- **THE LABEL RANGE LAW**: every recurrent label's digit field obeys the
seven-axis digit range law on the window (`< 3`, the
`vertex_digit_lt_three` shape, `GSTCanonicalSevenAxisBridge.lean:106-108`).
The chart's label population lives inside the composite's digit-coordinate
universe. -/
theorem labelDigitField_lt_three {n : ℕ} (v : Fin (n + 1) → ZMod 3)
    (j : ExoticPi (n + 1)) :
    labelDigitField v j < 3 :=
  Nat.mod_lt _ (by decide)

/-! ## §4 The carry budget swallows the label population (the minted law) -/

/-- **THE TERNARY-BASE RECEIPT**: `3 ^ k ≤ 4 ^ k` — the digit window's base
never exceeds the carry budget's base (the 3 → 4 base change: ternary
digits vs four carry channels, `vertex_carry_lt_four`'s `q < 4`). -/
theorem three_pow_le_four_pow (k : ℕ) : 3 ^ k ≤ 4 ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ j ih =>
      rw [pow_succ, pow_succ]
      exact Nat.mul_le_mul ih (by omega)

/-- **THE BASE CHANGE, STRICT**: `3 ^ (k + 1) < 4 ^ (k + 1)` — one live
window level (the `k + 1` of the basis) already separates the digit base
from the carry base. -/
theorem three_pow_lt_four_pow_succ (k : ℕ) : 3 ^ (k + 1) < 4 ^ (k + 1) := by
  have hle : 3 ^ k ≤ 4 ^ k := three_pow_le_four_pow k
  have hpos4 : (0 : ℕ) < 4 ^ k := Nat.pow_pos (by omega)
  have h1 : 3 ^ k * 3 ≤ 4 ^ k * 3 := Nat.mul_le_mul hle (Nat.le_refl 3)
  have h2 : 4 ^ k * 3 < 4 ^ k * 4 :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos4
  rw [pow_succ, pow_succ]
  exact lt_of_le_of_lt h1 h2

/-- **THE POPULATION CEILING AT THE RECORD'S LIVE CHART**: the recurrent
ternary label population of ANY world system `(World, J, U)` over the
record's chart is bounded by the full label space of the window —
`|recurrentLabels| ≤ 3 ^ (n + 1)`.  The valuation injection counts the
labels against the window's whole ternary Fintype (the corpus's own
population-ceiling proof for the radix labels,
`GSTArbitraryWorldCapacityCount.lean:163-178`, mirrored at the ternary
labels of the record's chart). -/
theorem live_population_ceiling (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) (World : Type)
    (J : NegligibleWorlds World) (n : ℕ)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (U : World → Submodule ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    Nat.card (recurrentLabels J.negligible b U) ≤ 3 ^ (n + 1) := by
  have hinj : Function.Injective
      (Subtype.val : recurrentLabels J.negligible b U → Fin (n + 1) → ZMod 3) := by
    intro a c h
    apply Subtype.ext
    exact h
  have hle := Nat.card_le_card_of_injective
    (Subtype.val : recurrentLabels J.negligible b U → Fin (n + 1) → ZMod 3) hinj
  have hcard : Nat.card (Fin (n + 1) → ZMod 3) = 3 ^ (n + 1) := by
    simp [Nat.card_eq_fintype_card, Fintype.card_pi, ZMod.card, Finset.prod_const]
  rw [hcard] at hle
  exact hle

/-- **THE MINTED LAW — THE CARRY BUDGET SWALLOWS THE LABEL POPULATION**:
the recurrent-label population of ANY world system over the record's chart
sits STRICTLY below the composite's carry budget at the chart's depth —
`|recurrentLabels| ≤ 3 ^ (n + 1) < 4 ^ (n + 1) = carryBudget (n + 1) 0`.
The C-2(ii) digit population dies inside the seven-axis nilpotence measure:
law-synthesis of the record's capacity world data (`LiveCapacityChart`,
`GSTUniversalGenuineClosure.lean:194-209`) with the composite's decreasing
measure (`carryBudget`, `GSTSevenAxisExoticComposition.lean:229`, built
from `vertex_carry_lt_four`'s `q < 4`).  Unconditional in the world system. -/
theorem carryBudget_swallows_population (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : ℕ) (World : Type)
    (J : NegligibleWorlds World) (n : ℕ)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (U : World → Submodule ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    Nat.card (recurrentLabels J.negligible b U) < carryBudget (n + 1) 0 := by
  have h1 := live_population_ceiling inp V p World J n b U
  have h2 : 3 ^ (n + 1) < 4 ^ (n + 1) := three_pow_lt_four_pow_succ n
  have h3 : carryBudget (n + 1) 0 = 4 ^ (n + 1) := carryBudget_surface (n + 1)
  rw [h3]
  exact lt_of_le_of_lt h1 h2

/-- **THE CAPACITY WITNESS IS UNDER THE BUDGET**: the strict ternary capacity
`3 ^ n` (the C-2(ii) cutoff of the record's live-chart conjunct,
`3 ^ n < |labels|`) is itself strictly below the composite's carry budget at
the chart's depth. -/
theorem live_capacity_under_budget (n : ℕ) :
    3 ^ n < carryBudget (n + 1) 0 := by
  have h1 : 3 ^ n ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 3 ^ (n + 1) < 4 ^ (n + 1) := three_pow_lt_four_pow_succ n
  have h3 : carryBudget (n + 1) 0 = 4 ^ (n + 1) := carryBudget_surface (n + 1)
  rw [h3]
  exact lt_of_le_of_lt h1 h2

/-- **THE BUDGET DECREASES INSIDE THE WINDOW**: the composite's decreasing
measure (`carryBudget_decreases`, `GSTSevenAxisExoticComposition.lean:240-247`)
is live at the chart's own window — one carry propagation strictly lowers the
remaining budget below level one. -/
theorem live_carryBudget_decreases (n : ℕ) :
    carryBudget (n + 1) 1 < carryBudget (n + 1) 0 :=
  carryBudget_decreases (n + 1) 0 (Nat.succ_pos n)

/-! ## §5 The defect at the chart -/

/-- **THE DEFECT'S NILPOTENCE AT THE CHART**: the digit-shift defect on the
chart's window is zero once the carry budget `4 ^ (n + 1)` exhausts
(`defect_digit_shift_nilpotent`, `GSTSevenAxisExoticComposition.lean:315-321`). -/
theorem live_defect_nilpotent (n : ℕ) :
    (digitShiftDefect (n + 1)) ^ (4 ^ (n + 1)) = 0 :=
  defect_digit_shift_nilpotent (n + 1)

/-- The digit-shift defect at the chart is nilpotent
(`digitShift_isNilpotent`, `GSTSevenAxisExoticComposition.lean:325-326`). -/
theorem live_defect_isNilpotent (n : ℕ) :
    IsNilpotent (digitShiftDefect (n + 1)) :=
  digitShift_isNilpotent (n + 1)

/-- Field receipt: the defect's action on the live composite is the
digit-shift of the chart's coordinate read (the composite's own
`exoticDefect_exotic`, `GSTSevenAxisExoticComposition.lean:357-359`). -/
theorem live_defect_exotic (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) (n : ℕ)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)
    (α : CodimensionPoint V.X p →₀ ZMod ell) :
    (exoticDefect (liveCompositeOf inp V p ell n b x α)).exotic
      = digitShiftDefect (n + 1) (chartCoordinates b x) :=
  rfl

/-- **THE COMPOSITE'S BUDGET EXHAUSTION AT THE LIVE CHART**: after `4 ^ (n + 1)`
defect iterations — the carry budget at the chart's depth — the live
composite's exotic lane is annihilated; only the dimensionless seven-axis
layers remain (`exotic_defect_budget_exhausts`,
`GSTSevenAxisExoticComposition.lean:382-386`). -/
theorem live_defect_budget_exhausts (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) (n : ℕ)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)
    (α : CodimensionPoint V.X p →₀ ZMod ell) :
    (exoticDefect^[4 ^ (n + 1)] (liveCompositeOf inp V p ell n b x α)).exotic = 0 :=
  exotic_defect_budget_exhausts (liveCompositeOf inp V p ell n b x α)

/-- **THE SATELLITE HAS SOURCES AT THE CHART**: the satellite read
`id - E` of the digit-shift defect on the chart's window is surjective —
the composite's exotic lane at the record's chart has sources at every
depth (`satellite_of_digit_shift`, `GSTSevenAxisExoticComposition.lean:332-336`,
consuming the owner's nilpotent telescope `satellite_sources`,
`GSTExoticSpaceConstruction.lean:22-24`). -/
theorem live_satellite_sources (n : ℕ) :
    Function.Surjective
      (GSTExoticSpaceConstruction.satelliteRead (digitShiftDefect (n + 1))) :=
  satellite_of_digit_shift (n + 1)

/-- **THE RECORD'S LATTICE AT THE LIVE CHART**: every mod-`ell` read of an
integral cycle of the record's world is the shadow of the exotic read of
the live composite built from that read — the round-5 compatibility square
(`red_lands_in_composite_image`, `GSTSevenAxisExoticComposition.lean:189-194`)
AT THE LIVE CHART, with the chart's window and the chart's coordinate read
of any class `x` of the fiber as the exotic lane. -/
theorem live_red_lands (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) (n : ℕ)
    (b : Module.Basis (Fin (n + 1)) ℚ
      (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p))
    (x : ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)
    (a : GSTIntegralCycleGroup.IntegralCycleGroup V p) :
    shadow V p ell
      (exoticRead (liveCompositeOf inp V p ell n b x
        (GSTArbitraryWorldExactness.red V p ell a)))
      = GSTArbitraryWorldExactness.red V p ell a :=
  (exoticRead_shadow _).trans rfl

/-! ## §6 The packaged headline — the bridge constructor -/

/-- **THE SEVEN-AXIS BRIDGE AT THE RECORD'S LIVE CHART (the headline)**.
From the live capacity configuration of the record's canonical family
(`LiveCapacityChart V (canonicalGenuineFamilyOf inp V) p` — the C-2 world
data: world type, negligible-world structure, basis, per-world family,
return law, ternary capacity, fold supply) and any amplitude layer `α`, a
seven-axis exotic composite exists at the chart's OWN window and basis
with:

* the chart's window as its depth (`S.depth = n + 1`) and the chart's
  coordinate read of the seed basis vector `b 0` — the unit digit field of
  §1 — as its exotic fiber;
* the amplitude layer `α` as its shadow layer, whose digit coordinates are
  the owner's `digit3` at stage zero — the dimensionless graph coordinates
  AS the chart algebra (§2's receipt, at every carrier);
* the chart's OWN world system's recurrent-label population strictly
  below the composite's carry budget at the chart's depth (§4's minted law).

One constructor statement; the C-2 conjuncts are consumed as the chart's
own data, never restated as gates of the composite. -/
theorem sevenAxisAtRecord (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) (h : LiveCapacityChart V (canonicalGenuineFamilyOf inp V) p)
    (α : CodimensionPoint V.X p →₀ ZMod ell) :
    ∃ (S : SevenAxisExotic V p ell) (n : ℕ)
      (b : Module.Basis (Fin (n + 1)) ℚ
        (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
      S.depth = n + 1 ∧
      (∀ c : CodimensionPoint V.X p,
          S.digit c = digit3 ((S.amplitude c).val) 0) ∧
      S.amplitude = α ∧
      HEq S.exotic (chartCoordinates b (b 0)) ∧
      (∃ (World : Type) (J : NegligibleWorlds World)
          (U : World → Submodule ℚ
            (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)),
          Nat.card (recurrentLabels J.negligible b U) < carryBudget (n + 1) 0) := by
  obtain ⟨World, J, n, b, U, _hdesc, _hcap, _hT⟩ := h
  refine ⟨liveCompositeOf inp V p ell n b (b 0) α, n, b, rfl, ?_, rfl, HEq.rfl,
    World, J, U, carryBudget_swallows_population inp V p World J n b U⟩
  intro c
  exact live_digit_eq_digit3 inp V p ell n b (b 0) α c

/-! ## Designated CI repair points (kernel verdict is CI's; no local build
by repo law) -/

/- * **P1 — `chartCoordinates`' window coercion**: `b.coord j x` elaborates
  `j : ExoticPi (n + 1)` against `Fin (n + 1)`.  The abbrev is reducible, so
  this is a defeq step; if the elaborator wants help, rewrite the body as
  `fun j : Fin (n + 1) => b.coord j x` (the return type still coerces).
* **P2 — `live_defect_budget_exhausts`' exponent**: the proof term
  `exotic_defect_budget_exhausts _` must unify `4 ^ (n + 1)` with
  `4 ^ S.depth` by projection reduction.  Fallback: prove it via
  `liveCompositeOf_depth` and `Eq.mpr`; do NOT change the statement.
* **P3 — `live_digit_eq_digit3`'s `show`**: the step unfolds
  `liveCompositeOf`'s digit field and `digit3` by delta; fallback
  `rw [digit3]` + `Nat.pow_zero` + `Nat.div_one` (statement unchanged).
* **P4 — `chartCoordinates_basis`'s `show`**: same delta step for
  `chartCoordinates`; fallback `unfold chartCoordinates` before the twin
  `simp [Module.Basis.coord, Finsupp.single_apply, eq_comm]`.
* **P5 — the ceiling's `simp` line**: verbatim from the kernel-green twin
  (`GSTArbitraryWorldCapacityCount.lean:176`, radix form); if the literal
  base `3` leaves a residue, replace by
  `Nat.pow_succ`-normalized `decide`-free `omega`-safe chain — the twin's
  variable-`q` form already closed this shape, so this is not expected. -/

/-! ## Receipts -/

#check @GSTSevenAxisAtRecord.chartCoordinates
#check @GSTSevenAxisAtRecord.liveCompositeOf
#check @GSTSevenAxisAtRecord.live_digit_eq_digit3
#check @GSTSevenAxisAtRecord.live_digit_dimensionless
#check @GSTSevenAxisAtRecord.labelDigitField_lt_three
#check @GSTSevenAxisAtRecord.carryBudget_swallows_population
#check @GSTSevenAxisAtRecord.live_capacity_under_budget
#check @GSTSevenAxisAtRecord.live_defect_budget_exhausts
#check @GSTSevenAxisAtRecord.live_satellite_sources
#check @GSTSevenAxisAtRecord.live_red_lands
#check @GSTSevenAxisAtRecord.sevenAxisAtRecord

/- The owner's primitives consumed (CI-checked citations). -/
#check GSTCanonicalSevenAxisBridge.digit3
#check GSTCanonicalSevenAxisBridge.carry4
#check GSTCanonicalSevenAxisBridge.vertex_carry_lt_four
#check GSTCardinalTernaryCapacity.recurrentLabels
#check GSTUniversalGenuineClosure.LiveCapacityChart
#check GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf
#check GSTSevenAxisExoticComposition.SevenAxisExotic
#check GSTSevenAxisExoticComposition.ExoticPi
#check GSTSevenAxisExoticComposition.carryBudget
#check GSTSevenAxisExoticComposition.digitShiftDefect
#check GSTSevenAxisExoticComposition.exoticRead
#check GSTArbitraryWorldExactness.red

#print axioms GSTSevenAxisAtRecord.chartCoordinates_add
#print axioms GSTSevenAxisAtRecord.chartCoordinates_basis
#print axioms GSTSevenAxisAtRecord.liveCompositeOf
#print axioms GSTSevenAxisAtRecord.live_digit_lt_three
#print axioms GSTSevenAxisAtRecord.live_carry_lt_four
#print axioms GSTSevenAxisAtRecord.live_digit_eq_digit3
#print axioms GSTSevenAxisAtRecord.live_digit_dimensionless
#print axioms GSTSevenAxisAtRecord.labelDigitField_lt_three
#print axioms GSTSevenAxisAtRecord.three_pow_le_four_pow
#print axioms GSTSevenAxisAtRecord.three_pow_lt_four_pow_succ
#print axioms GSTSevenAxisAtRecord.live_population_ceiling
#print axioms GSTSevenAxisAtRecord.carryBudget_swallows_population
#print axioms GSTSevenAxisAtRecord.live_capacity_under_budget
#print axioms GSTSevenAxisAtRecord.live_carryBudget_decreases
#print axioms GSTSevenAxisAtRecord.live_defect_nilpotent
#print axioms GSTSevenAxisAtRecord.live_defect_isNilpotent
#print axioms GSTSevenAxisAtRecord.live_defect_exotic
#print axioms GSTSevenAxisAtRecord.live_defect_budget_exhausts
#print axioms GSTSevenAxisAtRecord.live_satellite_sources
#print axioms GSTSevenAxisAtRecord.live_red_lands
#print axioms GSTSevenAxisAtRecord.sevenAxisAtRecord

end GSTSevenAxisAtRecord

end -- noncomputable section
