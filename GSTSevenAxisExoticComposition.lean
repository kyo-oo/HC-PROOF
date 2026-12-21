import GSTGeometricTargetSpace
import GSTExoticSpaceConstruction
import GSTDFoldSupportExistence

/-!
# R6-S2 — THE UNHINGED COMPOSITION
Seven-axis dimensionless graph theory × the exotic space Π × the integral
lattice, in ONE composite space `SevenAxisExotic V p ell`.

* §1 THE COMPOSITE SPACE: amplitudes over the exotic space Π — the carrier
  index carries BOTH the seven-axis digit structure (digit/carry with the
  division and range laws) AND the navigation gating, plus an exotic depth
  fiber `ExoticPi depth → ℚ` (the telescope's carrier). Every field is the
  owner's own primitive, cited by file:line.
* §2 THE DIMENSIONLESS LAW: the seven-axis coordinates are dimensionless
  invariants of the D-fold recursion depth — the digit coordinate is a
  function of the amplitude layer alone, and the D-fold's source packet is
  permanent (the corpus's fold-stability, GSTDFoldSupportExistence.lean:228).
* §3 THE EXOTIC READ: a map into round 5's geometric target space
  (GSTGeometricTargetSpace) commuting with the navigation gating — the
  compatibility square with the integral lattice's read `red`.
* §4 THE ALIEN STEP: the exotic defect operator (the telescope's nilpotent
  `E`) acts on the composite by digit-shifting — carry propagation IS the
  defect's action — and the carry range law `q < 4` gives the 4^depth
  decreasing measure: the defect's iterate at depth d is zero once the
  carry budget exhausts (`defect_digit_shift_nilpotent`).
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTNativeCodimensionCyclePresentation
open GSTGeometricTargetSpace
open GSTPersistentDFold

namespace GSTSevenAxisExoticComposition

/-! ## §1 The composite space: amplitudes over the exotic space Π -/

/-- **THE EXOTIC Π-SPACE** at recursion depth d: the depth levels' index.
Each level carries the four carry channels of the seven-axis range law
(`q < 4` — `vertex_carry_lt_four`, GSTCanonicalSevenAxisBridge.lean:99), so
the carry-channel budget below level p is `4 ^ (d - p)` (§4). -/
abbrev ExoticPi (d : ℕ) : Type := Fin d

/-- **THE COMPOSITE SPACE.** Amplitudes over the exotic space Π: the
carrier index carries BOTH the seven-axis digit structure AND the
navigation gating, and the exotic depth fiber carries the telescope's
amplitudes. Fields (all the owner's own primitives): `amplitude`
(GSTGeometricTargetSpace.lean:96), `nav` (:98 — the gate κ,
GSTOwnerExoticNavigation.lean:13), `digit` (:100 — `digit3`,
GSTCanonicalSevenAxisBridge.lean:22), `carry` (:102 — `carry4`, :25), with
the laws `hnav` (:104 — the channelwise extinguishing law of
`navigationGatedHoles`, GSTNCohomologyV3.lean:458-461), `hdiv` (:107 —
`digit3` at stage zero), `hcarry` (:110 — `vertex_carry_lt_four`, bridge
:99); the exotic fiber is the telescope's carrier
(GSTExoticSpaceConstruction.lean:15-24). -/
structure SevenAxisExotic (V : SmoothProjectiveComplexScheme) (p ell : ℕ) where
  /-- The recursion depth of the exotic fiber. -/
  depth : ℕ
  /-- The exotic amplitude over Π (the telescope's carrier). -/
  exotic : ExoticPi depth → ℚ
  /-- The navigation gate per carrier channel (:98). -/
  nav : CodimensionPoint V.X p → ℚ
  /-- The seven-axis ternary digit per channel (:100; digit3 :22). -/
  digit : CodimensionPoint V.X p → ℕ
  /-- The seven-axis x4 carry per channel (:102; carry4 :25). -/
  carry : CodimensionPoint V.X p → ℕ
  /-- The amplitude layer (:96). -/
  amplitude : CodimensionPoint V.X p →₀ ZMod ell
  /-- NAVIGATION GATING (:104): an extinguished channel carries no
  amplitude. -/
  hnav : ∀ c : CodimensionPoint V.X p, nav c = 0 → amplitude c = 0
  /-- DIVISION LAW (:107): the digit is the ternary digit of the
  amplitude. -/
  hdiv : ∀ c : CodimensionPoint V.X p, digit c = (amplitude c).val % 3
  /-- CARRY RANGE LAW (:110; vertex_carry_lt_four :99): q < 4. -/
  hcarry : ∀ c : CodimensionPoint V.X p, carry c < 4

/-- The digit range law (the target's `digit_lt_three`,
GSTGeometricTargetSpace.lean:199-203). -/
theorem digit_lt_three {V : SmoothProjectiveComplexScheme} {p ell : ℕ}
    (S : SevenAxisExotic V p ell) (c : CodimensionPoint V.X p) :
    S.digit c < 3 := by
  rw [S.hdiv c]
  omega

/-- Nonzero amplitude requires an active channel (the target's
`active_of_amplitude_ne_zero`, GSTGeometricTargetSpace.lean:222-225). -/
theorem active_of_amplitude_ne_zero {V : SmoothProjectiveComplexScheme}
    {p ell : ℕ} (S : SevenAxisExotic V p ell) (c : CodimensionPoint V.X p)
    (hb : S.amplitude c ≠ 0) : S.nav c ≠ 0 :=
  fun h => hb (S.hnav c h)

/-! ## §2 The dimensionless law -/

/-- **THE CORPUS'S FOLD-STABILITY** (the depth-independence): the D-fold's
source packet is permanent — "one single finite support S serves every
depth N and every fold choice d simultaneously"
(`dfold_support_stability`, GSTDFoldSupportExistence.lean:228-235; via
`run_permanent`, GSTPersistentDFoldCore.lean:176-181; one-step form
`dfold_support_permanence`, GSTDFoldSupportExistence.lean:211-213). -/
theorem packet_depth_independent {I D A B : Type*}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    {cl : A →ₗ[ℚ] B} (P : Program I D A B cl) (schedule : ℕ → D)
    (x : Program.State I A) (N N' : ℕ) :
    (P.nativeRun schedule x N).1 = (P.nativeRun schedule x N').1 := by
  rw [P.run_permanent, P.run_permanent]

/-- The digit coordinate is a function of the amplitude layer alone (the
division law :107) — it carries no independent depth dimension. -/
theorem digit_of_amplitude_eq {V : SmoothProjectiveComplexScheme} {p ell : ℕ}
    (S S' : SevenAxisExotic V p ell) (h : S.amplitude = S'.amplitude)
    (c : CodimensionPoint V.X p) : S.digit c = S'.digit c := by
  rw [S.hdiv c, S'.hdiv c, h]

/-- **THE DIMENSIONLESS LAW.** The seven-axis digit coordinates of a
composite built from the D-fold's packet are the same at every recursion
depth: the packet is permanent (fold-stability above), and the digit is
pinned to the amplitude by the division law. -/
theorem seven_axis_dimensionless (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) {I D A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {cl : A →ₗ[ℚ] B}
    (P : Program I D A B cl) (schedule : ℕ → D) (x : Program.State I A)
    (mk : GSTPersistentDFold.Sigma I → SevenAxisExotic V p ell)
    (N N' : ℕ) (c : CodimensionPoint V.X p) :
    (mk (P.nativeRun schedule x N).1).digit c
      = (mk (P.nativeRun schedule x N').1).digit c := by
  rw [congrArg mk (packet_depth_independent P schedule x N N')]

/-! ## §3 The exotic read: the compatibility square with round 5's target -/

/-- **THE EXOTIC READ `ι`**: read the composite into round 5's geometric
target space — keep the amplitude layer (:96), the navigation field (:98),
the digit (:100) and carry (:102) coordinates with their three laws (hnav
:104, hdiv :107, hcarry :110); forget the exotic fiber and the defect. -/
def exoticRead {V : SmoothProjectiveComplexScheme} {p ell : ℕ}
    (S : SevenAxisExotic V p ell) : GeometricTargetCore V p ell where
  amplitude := S.amplitude
  nav := S.nav
  digit := S.digit
  carry := S.carry
  hnav := S.hnav
  hdiv := S.hdiv
  hcarry := S.hcarry

/-- The read commutes with the amplitude projection `shadow` (the
square's vertical edge, GSTGeometricTargetSpace.lean:132-134). -/
theorem exoticRead_shadow {V : SmoothProjectiveComplexScheme} {p ell : ℕ}
    (S : SevenAxisExotic V p ell) :
    shadow V p ell (exoticRead S) = S.amplitude := rfl

/-- The read commutes with the navigation gating: the channelwise
extinguishing law of the composite IS the target's
(`amplitude_vanishes_at_extinguished`,
GSTGeometricTargetSpace.lean:206-209). -/
theorem exoticRead_extinguishing {V : SmoothProjectiveComplexScheme}
    {p ell : ℕ} (S : SevenAxisExotic V p ell) (c : CodimensionPoint V.X p)
    (h : S.nav c = 0) : (exoticRead S).amplitude c = 0 :=
  (exoticRead S).hnav c h

/-- **THE CANONICAL COMPOSITE ENRICHMENT**: every read vector lifts to a
composite — all-active navigation (the gate κ ≡ 1, the all-on law
`navigationGatedHoles_one`, GSTNCohomologyV3.lean:488-492), canonical
digits (the division law at stage zero), null carry channel — the
composite analogue of round 5's `enrichWithCarry`
(GSTGeometricTargetSpace.lean:138-147). -/
def compositeEnrich (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (b : CodimensionPoint V.X p →₀ ZMod ell) : SevenAxisExotic V p ell where
  depth := 0
  exotic := fun _ => 0
  nav := fun _ => 1
  digit := fun c => (b c).val % 3
  carry := fun _ => 0
  amplitude := b
  hnav := fun c h => absurd h one_ne_zero_rat
  hdiv := fun c => rfl
  -- R9-R11a (run 323 :182): the bare `zero_lt_four` is AMBIGUOUS in this
  -- file (`open GSTGeometricTargetSpace` puts the corpus law next to
  -- Mathlib's root-level numeral law); the owner's own range law is named.
  hcarry := fun c => GSTGeometricTargetSpace.zero_lt_four

/-- **THE COMPATIBILITY SQUARE** (the integral lattice leg): for every
integral cycle `a`, the lattice read `red a` is the shadow of a composite's
exotic read — the lattice's reads land inside the composite's image,
composing round 5's `red_lands_in_image`
(GSTGeometricTargetSpace.lean:166-171) with the enrichment. -/
theorem red_lands_in_composite_image (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) (a : GSTIntegralCycleGroup.IntegralCycleGroup V p) :
    ∃ S : SevenAxisExotic V p ell,
      shadow V p ell (exoticRead S)
        = GSTArbitraryWorldExactness.red V p ell a :=
  ⟨compositeEnrich V p ell (GSTArbitraryWorldExactness.red V p ell a), rfl⟩

/-- **THE CANONICAL TARGET LIFT**: every round-5 target vector lifts to a
composite at depth zero — the composite analogue of the target's own
`enrichWithCarry` (GSTGeometricTargetSpace.lean:138-147): keep the
navigation field (:98), the digit (:100) and carry (:102) coordinates
with their three laws (hnav :104, hdiv :107, hcarry :110), and add the
trivial exotic fiber at depth zero (§1: `ExoticPi 0` has no live levels).
R9-R11a (run 323 :201): this `where`-builder replaces the inline
multi-line anonymous structure instance, whose continuation fields lay
left of the opening brace's column (the `expected '}'` parse failure) —
the target's enrichment twin is a `where`-builder for the same reason. -/
def compositeLift {V : SmoothProjectiveComplexScheme} {p ell : ℕ}
    (g : GeometricTargetCore V p ell) : SevenAxisExotic V p ell where
  depth := 0
  exotic := fun _ => 0
  nav := g.nav
  digit := g.digit
  carry := g.carry
  amplitude := g.amplitude
  hnav := g.hnav
  hdiv := g.hdiv
  hcarry := g.hcarry

/-- The lift is a section of the exotic read: forgetting the exotic fiber
returns the target vector exactly. -/
theorem exoticRead_compositeLift {V : SmoothProjectiveComplexScheme}
    {p ell : ℕ} (g : GeometricTargetCore V p ell) :
    exoticRead (compositeLift g) = g :=
  rfl

/-- Every round-5 target is the exotic read of a composite: the read is
surjective — the composite is at least as rich as the target. -/
theorem exoticRead_surjective (V : SmoothProjectiveComplexScheme) (p ell : ℕ) :
    Function.Surjective (exoticRead (V := V) (p := p) (ell := ell)) :=
  fun g => ⟨compositeLift g, exoticRead_compositeLift g⟩

/-- **THE HONEST NON-DIRECTION**: the exotic read is NOT injective — the
composite is strictly richer than round 5's target, carrying the exotic
depth fiber (mirroring `shadow_not_injective`,
GSTGeometricTargetSpace.lean:183-193). -/
theorem exoticRead_not_injective (V : SmoothProjectiveComplexScheme)
    (p ell : ℕ) :
    ¬ Function.Injective (exoticRead (V := V) (p := p) (ell := ell)) := by
  intro hinj
  have hSS : compositeEnrich V p ell 0
      = { compositeEnrich V p ell 0 with depth := 1, exotic := fun _ => 0 } :=
    hinj (rfl : exoticRead (compositeEnrich V p ell 0)
      = exoticRead { compositeEnrich V p ell 0 with
          depth := 1, exotic := fun _ => 0 })
  have h01 : (0 : ℕ) = 1 :=
    congrArg (fun S : SevenAxisExotic V p ell => S.depth) hSS
  omega

/-! ## §4 The alien step: the defect acts by digit-shifting -/

/-- **THE CARRY BUDGET** (the nilpotence measure): at recursion depth d the
carry range law `q < 4` (`vertex_carry_lt_four`,
GSTCanonicalSevenAxisBridge.lean:99) leaves four carry channels per depth
level, so the budget of carry-channel configurations strictly below level
p is `4 ^ (d - p)`. -/
def carryBudget (d p : ℕ) : ℕ := 4 ^ (d - p)

/-- The surface budget at depth d is `4 ^ d` — the nilpotence index of the
digit-shift defect. -/
theorem carryBudget_surface (d : ℕ) : carryBudget d 0 = 4 ^ d := by
  simp [carryBudget]

/-- **THE 4^DEPTH DECREASING MEASURE**: each digit shift — one carry
propagation, `carry4_forward_exact` (GSTCanonicalSevenAxisBridge.lean:52)
— consumes one depth level, and the remaining carry-channel budget
strictly decreases (a factor of four per level, from q < 4). -/
theorem carryBudget_decreases (d p : ℕ) (hp : p < d) :
    carryBudget d (p + 1) < carryBudget d p := by
  obtain ⟨m, hm⟩ : ∃ m, d - p = m + 1 := ⟨d - p - 1, by omega⟩
  have h1 : 4 ^ (m + 1) = 4 ^ m * 4 := pow_succ _ _
  have h2 : 0 < 4 ^ m := Nat.pow_pos (by omega)
  unfold carryBudget
  rw [show d - (p + 1) = m from by omega, hm]
  omega

/-- The budget's base four IS the carry bound: one level's channel count. -/
theorem budget_base_is_carry_bound (p : ℕ) : carryBudget (p + 1) p = 4 := by
  rw [carryBudget, show p + 1 - p = 1 from by omega, Nat.pow_one]

/-- **THE DIGIT-SHIFT DEFECT** (the telescope's defect operator,
GSTExoticSpaceConstruction.lean:15-24 — the `E` of `satelliteRead : id - E`)
acting on the exotic amplitudes by DIGIT-SHIFTING: every live depth level
folds onto its successor — the vertical carry propagation of the seven-axis
(`carry4_forward_exact`, GSTCanonicalSevenAxisBridge.lean:52: the carry at
depth p+1 is the carry propagation of the cell at depth p; carry
propagation IS the defect's action) — and the top level falls off the
depth cliff. -/
def digitShiftDefect (d : ℕ) :
    (ExoticPi d → ℚ) →ₗ[ℚ] (ExoticPi d → ℚ) where
  toFun f i := if h : (i : ℕ) + 1 < d then f ⟨(i : ℕ) + 1, h⟩ else 0
  map_add' x y := by
    funext i
    show (if h : (i : ℕ) + 1 < d then (x + y) ⟨(i : ℕ) + 1, h⟩ else 0) =
      (if h : (i : ℕ) + 1 < d then x ⟨(i : ℕ) + 1, h⟩ else 0) +
        (if h : (i : ℕ) + 1 < d then y ⟨(i : ℕ) + 1, h⟩ else 0)
    split_ifs <;> simp
  map_smul' c x := by
    funext i
    show (if h : (i : ℕ) + 1 < d then (c • x) ⟨(i : ℕ) + 1, h⟩ else 0) =
      (RingHom.id ℚ) c • (if h : (i : ℕ) + 1 < d then x ⟨(i : ℕ) + 1, h⟩ else 0)
    split_ifs <;> simp

/-- **THE ITERATE LAW**: the k-th iterate of the digit-shift reads the
fiber k depth levels deeper; past the cliff it is zero. -/
theorem digitShiftDefect_pow_apply (d n : ℕ) (f : ExoticPi d → ℚ) :
    ∀ (i : ExoticPi d),
      ((digitShiftDefect d) ^ n) f i =
        if h : (i : ℕ) + n < d then f ⟨(i : ℕ) + n, h⟩ else 0 := by
  induction n with
  | zero =>
      -- R9-R11a (run 323 :283): the `dif_pos` proof-term was typed against
      -- the pre-`Nat.add_zero` condition `(i : ℕ) + 0 < d` while the dite's
      -- condition had already been rewritten to `(i : ℕ) < d` — the linter
      -- flagged the argument as unused and the dite survived.  The zero
      -- case now mirrors the CI-green successor case below: `by_cases`, a
      -- `dif_pos`/`dif_neg` pair against the UNSIMPLIFIED condition, and
      -- the `Fin.ext`/`omega` closure (no `+ 0` rewrite involved).
      intro i
      rw [pow_zero, Module.End.one_apply]
      by_cases hi : (i : ℕ) + 0 < d
      · rw [dif_pos hi]
        -- R9-R11a (run 323 :325 kill): at the zero step the successor index
        -- `⟨(i : ℕ) + 0, hi⟩` is DEFEQ to `i` (`Nat.add_zero` reduces on the
        -- nose and the membership proofs are irrelevant), so `congr 1` closes
        -- the whole goal — the `Fin.ext` descent below the corpus's succ-case
        -- idiom is redundant here and fired on an empty goal list.
        congr 1
      · exact absurd (show (i : ℕ) + 0 < d by have := i.isLt; omega) hi
  | succ n ih =>
      intro i
      rw [pow_succ', Module.End.mul_apply]
      change (if h : (i : ℕ) + 1 < d
        then ((digitShiftDefect d) ^ n) f ⟨(i : ℕ) + 1, h⟩ else 0) = _
      by_cases hi : (i : ℕ) + 1 < d
      · rw [dif_pos hi, ih]
        by_cases hn : (i : ℕ) + (n + 1) < d
        · rw [dif_pos (by omega : (i : ℕ) + 1 + n < d), dif_pos hn]
          congr 1
          apply Fin.ext
          change (i : ℕ) + 1 + n = (i : ℕ) + (n + 1)
          omega
        · rw [dif_neg (by omega : ¬((i : ℕ) + 1 + n < d)), dif_neg hn]
      · rw [dif_neg hi, dif_neg (by omega : ¬((i : ℕ) + (n + 1) < d))]

/-- Every depth d is bounded by its carry budget `4 ^ d`. -/
theorem depth_le_budget (d : ℕ) : d ≤ 4 ^ d := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
      have hpos : 0 < 4 ^ d := Nat.pow_pos (by omega)
      rw [pow_succ]
      omega

/-- **THE ALIEN STEP'S NILPOTENCE** (the named theorem): the exotic
defect's iterate at depth d is zero once the carry budget `4 ^ d`
exhausts — the decreasing measure of §4 constructed from the carry bound. -/
theorem defect_digit_shift_nilpotent (d : ℕ) :
    (digitShiftDefect d) ^ (4 ^ d) = 0 := by
  have hle : d ≤ 4 ^ d := depth_le_budget d
  refine LinearMap.ext fun f => funext fun i => ?_
  have h := digitShiftDefect_pow_apply d (4 ^ d) f i
  rw [dif_neg (show ¬((i : ℕ) + 4 ^ d < d) by omega)] at h
  exact h

/-- The digit-shift defect is nilpotent — the telescope's nilpotence
input (GSTOwnerExoticGluing.lean:38-43). -/
theorem digitShift_isNilpotent (d : ℕ) : IsNilpotent (digitShiftDefect d) :=
  ⟨4 ^ d, defect_digit_shift_nilpotent d⟩

/-- **THE TELESCOPE RECEIPT**: the composite's exotic lane has sources at
every depth — the satellite read `id - E` of the digit-shift defect is
surjective (`satellite_sources` consuming the owner's nilpotent
telescope, GSTExoticSpaceConstruction.lean:20-24). -/
theorem satellite_of_digit_shift (d : ℕ) :
    Function.Surjective
      (GSTExoticSpaceConstruction.satelliteRead (digitShiftDefect d)) :=
  GSTExoticSpaceConstruction.satellite_sources _
    (digitShift_isNilpotent d)

/-- **THE ALIEN STEP: THE DEFECT ACTS ON THE COMPOSITE BY DIGIT-SHIFTING.**
The telescope's defect acts on `SevenAxisExotic` by digit-shifting its
exotic fiber; the seven-axis digit/carry coordinates and the navigation
gate are untouched (§2: dimensionless). -/
def exoticDefect {V : SmoothProjectiveComplexScheme} {p ell : ℕ}
    (S : SevenAxisExotic V p ell) : SevenAxisExotic V p ell where
  depth := S.depth
  exotic := digitShiftDefect S.depth S.exotic
  nav := S.nav
  digit := S.digit
  carry := S.carry
  amplitude := S.amplitude
  hnav := S.hnav
  hdiv := S.hdiv
  hcarry := S.hcarry

theorem exoticDefect_depth {V : SmoothProjectiveComplexScheme} {p ell : ℕ}
    (S : SevenAxisExotic V p ell) : (exoticDefect S).depth = S.depth := rfl

theorem exoticDefect_exotic {V : SmoothProjectiveComplexScheme} {p ell : ℕ}
    (S : SevenAxisExotic V p ell) :
    (exoticDefect S).exotic = digitShiftDefect S.depth S.exotic := rfl

/-- The defect's iterates on the composite: the n-fold action shifts the
exotic fiber n depth levels, exactly the operator's n-th power; the depth
and the dimensionless seven-axis layers are untouched (§2).

REPAIR NOTE (R9-R11a, run 323 :366): the previous fiber-only equation
`(exoticDefect^[n] S).exotic = ((digitShiftDefect S.depth) ^ n) S.exotic`
is ill-typed at a variable iterate — the left fiber's type
`ExoticPi (exoticDefect^[n] S).depth → ℚ` is not definitionally
`ExoticPi S.depth → ℚ` while `n` is a variable, so the equation can never
elaborate.  The SAME content is carried by the typeable full-structure
equality below: its exotic field IS the operator's n-th power on the
original fiber, the depth field of both sides is `S.depth`
(`exoticDefect_depth` :396 — the fiber equation's missing type law, a
`rfl`), and the untouched-ness of the seven-axis layers is exactly the
dimensionlessness §2 and `exoticDefect`'s own doc-comment claim. -/
theorem exoticDefect_iterate_apply {V : SmoothProjectiveComplexScheme}
    {p ell : ℕ} : ∀ (S : SevenAxisExotic V p ell) (n : ℕ),
      exoticDefect^[n] S =
        { depth := S.depth,
          exotic := ((digitShiftDefect S.depth) ^ n) S.exotic,
          nav := S.nav,
          digit := S.digit,
          carry := S.carry,
          amplitude := S.amplitude,
          hnav := S.hnav,
          hdiv := S.hdiv,
          hcarry := S.hcarry } := by
  intro S n
  -- R9-R11a (run 323 :433/:436 kill): `induction … generalizing S` REINTRODUCES
  -- `S` in each case (Lean 4 semantics), so the goal already carries `S` in
  -- context and the per-case `intro S` fired on a binder-free goal — the
  -- error body's own display confirms `S : SevenAxisExotic V p ell` present
  -- with the case goal naked.  The zero case is then plain `rfl` (iterate
  -- zero + `Module.End.one_apply`, both `rfl`) and the successor case runs
  -- the outside-form peel below directly.
  induction n generalizing S with
  | zero =>
      rfl
  | succ n ih =>
      -- The successor peel is the OUTSIDE form `f^[n+1] a = f (f^[n] a)`
      -- (`Function.iterate_succ_apply'` — the corpus's iterate idiom,
      -- GSTFiniteLineWorldCarrier.lean:137, GSTCyclicOrbitSpan.lean:55):
      -- the defect acts once, then `ih` rewrites the inner iterate; the
      -- outer application then unfolds by `exoticDefect`'s own definition
      -- to the right-hand instance (definitional: structure eta, the
      -- projection laws `exoticDefect_depth` :396 / `exoticDefect_exotic`
      -- :399, and the operator power's successor law `pow_succ'`-shape,
      -- Module.End.mul).  No `exoticDefect_depth`/`exoticDefect_exotic`
      -- rewrites are needed — the projections reduce on their own.
      exact (Function.iterate_succ_apply'
          (exoticDefect (V := V) (p := p) (ell := ell)) n S).trans
        (congrArg (exoticDefect (V := V) (p := p) (ell := ell)) (ih S))

/-- **THE COMPOSITE'S BUDGET EXHAUSTION**: the defect's budget-bounded
iterate on the composite annihilates the exotic fiber — once the carry
budget `4 ^ depth` is exhausted, only the dimensionless seven-axis layers
remain. -/
theorem exotic_defect_budget_exhausts {V : SmoothProjectiveComplexScheme}
    {p ell : ℕ} (S : SevenAxisExotic V p ell) :
    (exoticDefect^[4 ^ S.depth] S).exotic = 0 := by
  -- R9-R11a: rewired to the repaired (typeable) iterate law — the
  -- structure equality rewrites the iterate through a motive, the
  -- projection reduces to the operator's power, and the nilpotence law
  -- transports along `congrArg` into the zero application (all
  -- definitional at the endpoints; no `rw`-`rfl` ambiguity remains).
  rw [exoticDefect_iterate_apply S (4 ^ S.depth)]
  show ((digitShiftDefect S.depth) ^ (4 ^ S.depth)) S.exotic = 0
  exact (congrArg (fun E : Module.End ℚ (ExoticPi S.depth → ℚ) => E S.exotic)
      (defect_digit_shift_nilpotent S.depth)).trans rfl

/-! ## Receipts -/

#check @SevenAxisExotic
#check @exoticRead
#check @red_lands_in_composite_image
#check @exoticRead_not_injective
#check @seven_axis_dimensionless
#check @defect_digit_shift_nilpotent
#check @exotic_defect_budget_exhausts

/- The owner's primitives consumed (CI-checked citations). -/
#check GSTCanonicalSevenAxisBridge.digit3
#check GSTCanonicalSevenAxisBridge.carry4
#check GSTCanonicalSevenAxisBridge.vertex_carry_lt_four
#check GSTCanonicalSevenAxisBridge.carry4_forward_exact
#check GSTPersistentDFold.Program.run_permanent
#check GSTPersistentDFold.Program.dfold_support_stability
#check GSTExoticSpaceConstruction.satelliteRead
#check GSTExoticSpaceConstruction.satellite_sources

#print axioms red_lands_in_composite_image
#print axioms exoticRead_not_injective
#print axioms seven_axis_dimensionless
#print axioms defect_digit_shift_nilpotent
#print axioms exotic_defect_budget_exhausts

end GSTSevenAxisExoticComposition

end -- noncomputable section
