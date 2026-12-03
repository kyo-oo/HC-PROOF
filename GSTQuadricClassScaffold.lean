import Mathlib
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import GSTQuadricHodgeData
import GSTComponentCohomologyZero

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# GATE B — THE QUADRIC CLASS SCAFFOLD (FARM-B: the honest-class reduction lemmas)

THE REDUCTION LAYER of the quadric world's honest-class gate (GATE B of
strike 128's frozen plug-in interface).  `GSTQuadricHodgeData.lean`
assembles the quadric Hodge data and executes the closure from the gates

```
(A : AnalytificationData (quadricWorld m))
(κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
(hκne : ∀ p, p ≤ 2*m → p ≠ m → κ p ≠ 0)
(hmono₀ : ∀ x : RationalSingularCohomology A 0, ∃ r : ℚ, x = r • κ 0)
(α β : RationalSingularCohomology A (2 * m))
(hαβ : LinearIndependent ℚ ![α, β])
```

(`GSTQuadricHodgeData.lean:972-978`).  Those gates are the honest
residuals: the classes themselves and their honesty.  This module FORGES NO
CLASS and ASSUMES NO GATE — it delivers the reduction lemmas that tell the
next battles exactly which inputs discharge which gate, each transposed
from a green pattern of the finite-line world (the campaign's only
complete positive-dimensional template):

* **§1 THE H⁰ MONOGENICITY ROUTE** (`mono_of_pathJoined`): for ANY
  analytification of the quadric world, the monogenicity of the rational
  degree-zero singular cohomology follows from PATH-JOINEDNESS of the
  space and the nonvanishing of `κ 0`.  Engine: the corpus's component H⁰
  machine `componentCohomologyZeroEquiv` (`GSTComponentCohomologyZero.lean:492`)
  on the subsingleton `ZerothHomotopy` of a path-joined space — the
  one-component (M = 1) case of the finite-line weight-zero span law
  `span_range_finiteLineComponentClass` (`GSTFiniteLineGeneralMLaw.lean:417-445`).
* **§2 THE NONVANISHING ROUTE** (`ne_zero_of_map_ne_zero`,
  `ne_zero_of_reading_one`, `ne_zero_of_section`): the raw content of the
  finite-line point-class nonvanishing `spherePointClass_ne_zero`
  (`GSTSphereUnionPointClassGate.lean:103-109`, the restriction reading) and
  its section engine `incl_collapse_section`
  (`GSTSingularCohomologyMaps.lean:361-365`).
* **§3 THE INDEPENDENCE ROUTE** (`independent_of_pair_readings`): the raw
  content of the finite-line point-class independence `spherePointClass_indep`
  (`GSTSphereUnionPointClassGate.lean:114-133`, the slice restriction
  isolating one coefficient); composed with §0 of the quadric data
  (`exists_pair_functionals`, `GSTQuadricHodgeData.lean:176-196`, the
  annihilator route) this is an EQUIVALENCE (`independent_iff_pair_functionals`).

Every theorem names the gate it serves and cites its green pattern.  No
`sorry`, no new axioms, no `native_decide`.  A GitHub CI lane owns the
kernel check once this module is registered (repo law: no local Lean).
-/

set_option maxHeartbeats 200000000
set_option maxRecDepth 1000000

noncomputable section

open CategoryTheory
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTComponentCohomologyZero
open GSTQuadricWorld
open GSTQuadricHodgeData

namespace GSTQuadricClassScaffold

/-! ## §0.5 The local instance bridges (the wave-63 §0 discipline) -/

/-- The rational singular cohomology of any analytification carries its
module structure through the underlying singular cohomology object (the
bridge discipline of `GSTQuadricHodgeData.lean:110-118`). -/
local instance (priority := high) instHModule
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    Module ℚ (RationalSingularCohomology A n) :=
  inferInstanceAs (Module ℚ (singularCohomologyOf A.space n))

/-- The `AddCommGroup`-structure bridge, same discipline. -/
local instance (priority := high) instHAddCommGroup
    {V : SmoothProjectiveComplexScheme} (A : AnalytificationData V) (n : Nat) :
    AddCommGroup (RationalSingularCohomology A n) :=
  inferInstanceAs (AddCommGroup (singularCohomologyOf A.space n))

/-! ## §1 THE H⁰ MONOGENICITY ROUTE (GATE B: `hmono₀`) -/

/-- **THE PATH-COMPONENT COLLAPSE.**  In a path-joined space the
path-component quotient is a subsingleton: every component is
`ZerothHomotopy.mk x` (`mk_surjective`), and any two are equal by
`ZerothHomotopy.sound`.  Serves GATE B (`hmono₀`).  Green pattern: the
kernel-cocycle calculus of `GSTComponentCohomologyZero.lean:398-402`
(`ZerothHomotopy.sound` on a `Path`) and `:426` (`mk_surjective`). -/
theorem subsingleton_zerothHomotopy_of_pathJoined {X : Type} [TopologicalSpace X]
    (hpath : ∀ x y : X, Path x y) : Subsingleton (ZerothHomotopy X) := by
  intro a b
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
  exact ZerothHomotopy.sound (hpath x y)

/-- **THE H⁰ MONOGENICITY REDUCTION.**  Serves GATE B (`hmono₀`, the
`GSTQuadricHodgeData.lean:976` gate).  At ANY analytification `A` of the
quadric world: if the space is path-joined and `κ 0 ≠ 0`, then every
rational degree-zero singular cohomology class is a rational multiple of
`κ 0` — exactly the monogenicity the closure consumes.

Proof: the component H⁰ machine `componentCohomologyZeroEquiv A`
(`GSTComponentCohomologyZero.lean:492`) on the subsingleton component
quotient — every H⁰ class is a scalar function on the components; the
function of `κ 0` is nonzero (the machine is an equivalence); the
coefficient is the ratio of the two readings.  This is the M = 1 case of
the finite-line weight-zero span law `span_range_finiteLineComponentClass`
(`GSTFiniteLineGeneralMLaw.lean:417-445`, the same machine at
`componentCohomologyZeroEquivFinM`). -/
theorem mono_of_pathJoined (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (hκ0 : κ 0 ≠ 0)
    (hpath : ∀ x y : ↥A.space, Path x y) :
    ∀ x : RationalSingularCohomology A 0, ∃ r : ℚ, x = r • κ 0 := by
  have hsub : Subsingleton (ZerothHomotopy ↥A.space) :=
    subsingleton_zerothHomotopy_of_pathJoined hpath
  -- the component quotient is inhabited (a nonzero class reads nonzero
  -- somewhere: the machine is an equivalence)
  have hnonempty : Nonempty (ZerothHomotopy ↥A.space) := by
    by_contra hne
    have hzero : componentCohomologyZeroEquiv A (κ 0) = 0 := by
      funext z
      exact absurd ⟨z⟩ hne
    exact hκ0 ((componentCohomologyZeroEquiv A).injective
      (hzero.trans (LinearEquiv.map_zero (componentCohomologyZeroEquiv A)).symm))
  obtain ⟨z₀⟩ := hnonempty
  have hκ : ∀ z : ZerothHomotopy ↥A.space,
      componentCohomologyZeroEquiv A (κ 0) z =
        componentCohomologyZeroEquiv A (κ 0) z₀ :=
    fun z => congrArg (componentCohomologyZeroEquiv A (κ 0))
      (@Subsingleton.elim (ZerothHomotopy ↥A.space) hsub z z₀)
  -- the reading of κ 0 is nonzero (a zero reading would force κ 0 = 0
  -- through the machine)
  have hg0 : componentCohomologyZeroEquiv A (κ 0) z₀ ≠ 0 := by
    intro h
    apply hκ0
    apply (componentCohomologyZeroEquiv A).injective
    have hzero : componentCohomologyZeroEquiv A (κ 0) = 0 :=
      funext (fun z => (hκ z).trans h)
    exact hzero.trans (LinearEquiv.map_zero (componentCohomologyZeroEquiv A)).symm
  intro x
  refine ⟨componentCohomologyZeroEquiv A x z₀ *
    (componentCohomologyZeroEquiv A (κ 0) z₀)⁻¹, ?_⟩
  apply (componentCohomologyZeroEquiv A).injective
  funext z
  have hx : componentCohomologyZeroEquiv A x z = componentCohomologyZeroEquiv A x z₀ :=
    congrArg (componentCohomologyZeroEquiv A x)
      (@Subsingleton.elim (ZerothHomotopy ↥A.space) hsub z z₀)
  -- the machine is linear: the reading of the multiple is the multiple of
  -- the reading (the green `LinearEquiv.map_smul` of
  -- `GSTRealizationWeld.lean:158`)
  have hsmul : componentCohomologyZeroEquiv A
      ((componentCohomologyZeroEquiv A x z₀ *
        (componentCohomologyZeroEquiv A (κ 0) z₀)⁻¹) • κ 0) =
      (componentCohomologyZeroEquiv A x z₀ *
        (componentCohomologyZeroEquiv A (κ 0) z₀)⁻¹) •
        componentCohomologyZeroEquiv A (κ 0) :=
    LinearEquiv.map_smul (componentCohomologyZeroEquiv A) _ (κ 0)
  calc componentCohomologyZeroEquiv A x z
      = componentCohomologyZeroEquiv A x z₀ := hx
    _ = (componentCohomologyZeroEquiv A x z₀ *
          (componentCohomologyZeroEquiv A (κ 0) z₀)⁻¹) *
          componentCohomologyZeroEquiv A (κ 0) z₀ := by
        rw [← mul_assoc, inv_mul_cancel₀ hg0, mul_one]
    _ = (componentCohomologyZeroEquiv A x z₀ *
          (componentCohomologyZeroEquiv A (κ 0) z₀)⁻¹) *
          componentCohomologyZeroEquiv A (κ 0) z := by rw [hκ z]
    _ = (componentCohomologyZeroEquiv A x z₀ *
          (componentCohomologyZeroEquiv A (κ 0) z₀)⁻¹) •
          componentCohomologyZeroEquiv A (κ 0) z := (smul_eq_mul _ _).symm
    _ = ((componentCohomologyZeroEquiv A x z₀ *
            (componentCohomologyZeroEquiv A (κ 0) z₀)⁻¹) •
          componentCohomologyZeroEquiv A (κ 0)) z := (Pi.smul_apply _ _ z).symm
    _ = componentCohomologyZeroEquiv A
          ((componentCohomologyZeroEquiv A x z₀ *
            (componentCohomologyZeroEquiv A (κ 0) z₀)⁻¹) • κ 0) z :=
      congrArg (fun w : ZerothHomotopy ↥A.space → ℚ => w z) hsmul.symm

/-- **THE H⁰ MONOGENICITY AT THE FROZEN GATE SHAPE.**  Serves GATE B
(`hmono₀`).  The nonvanishing of `κ 0` is an instance of the closure's own
nonvanishing gate `hκne` (`GSTQuadricHodgeData.lean:975`); the
`0 ≠ m` side condition is the quadric data's own `NeZero` arithmetic
(`GSTQuadricHodgeData.lean:661-663`). -/
theorem mono₀_of_gates (m : ℕ) [NeZero m] (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (hκne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → κ p ≠ 0)
    (hpath : ∀ x y : ↥A.space, Path x y) :
    ∀ x : RationalSingularCohomology A 0, ∃ r : ℚ, x = r • κ 0 := by
  have h0m : (0 : ℕ) ≠ m := by
    have hm : 0 < m := Nat.pos_of_neZero m
    omega
  exact mono_of_pathJoined m A κ (hκne 0 (by omega) h0m) hpath

/-- **THE PATH-CONNECTED-SPACE FORM.**  Serves GATE B (`hmono₀`).  The
same reduction stated on the type-class: `PathConnectedSpace.somePath`
is the path-joinedness input (the pinned API the vendored
`HamSandwich/SphereOddDegree/AlgebraicTopology/SingularH0Q.lean:88`
consumes green). -/
theorem mono₀_of_pathConnectedSpace (m : ℕ) [NeZero m]
    (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (hκne : ∀ p : ℕ, p ≤ 2 * m → p ≠ m → κ p ≠ 0)
    [PathConnectedSpace ↥A.space] :
    ∀ x : RationalSingularCohomology A 0, ∃ r : ℚ, x = r • κ 0 :=
  mono₀_of_gates m A κ hκne PathConnectedSpace.somePath

/-- **THE WEIGHT-ZERO SPAN FORM.**  Serves GATE B (`hmono₀`, read as the
`hspan` input of the rank-one atlas `GSTQuadricHodgeData.lean:289-299` at
weight zero): the monogenic H⁰ is exactly the rational span of `κ 0` —
the one-class case of `span_range_finiteLineComponentClass`
(`GSTFiniteLineGeneralMLaw.lean:417`), via the closure's own membership
step (`GSTQuadricHodgeData.lean:1042-1049`). -/
theorem span_kappa_zero_eq_top (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (hκ0 : κ 0 ≠ 0)
    (hpath : ∀ x y : ↥A.space, Path x y) :
    Submodule.span ℚ ({κ 0} : Set (RationalSingularCohomology A 0)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨r, hr⟩ :=
    mono_of_pathJoined m A κ hκ0 hpath x
  exact Submodule.mem_span_singleton.mpr ⟨r, hr.symm⟩

/-! ## §2 THE NONVANISHING ROUTE (GATE B: `hκne`) -/

/-- **THE NONVANISHING-FROM-READING LEMMA.**  Serves GATE B (`hκne`).  A
class is nonzero when a linear functional reads nonzero on it.  Green
pattern: `GSTSphereUnionPointClassGate.lean:103-109`
(`spherePointClass_ne_zero`: `intro h; exact hω (by rw [← …, h, map_zero])`
— the on-slice restriction reading the nonzero sphere class). -/
theorem ne_zero_of_map_ne_zero {X Y : Type} [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Y] [Module ℚ Y] (f : X →ₗ[ℚ] Y) (c : X) (h : f c ≠ 0) :
    c ≠ 0 := by
  intro hc
  exact h (by rw [hc, map_zero])

/-- **THE READING-ONE FORM.**  Serves GATE B (`hκne`).  A class on which a
rational functional reads `1` is nonzero. -/
theorem ne_zero_of_reading_one {X : Type} [AddCommGroup X] [Module ℚ X]
    (f : X →ₗ[ℚ] ℚ) (c : X) (h : f c = 1) : c ≠ 0 :=
  ne_zero_of_map_ne_zero f c (by rw [h]; exact one_ne_zero)

/-- **THE SECTION FORM.**  Serves GATE B (`hκne`).  A nonzero class stays
nonzero under a linear map with a left inverse (a section).  Green
pattern: the restriction-section engine `incl_collapse_section`
(`GSTSingularCohomologyMaps.lean:361-365`) composed with the reading
lemma — the exact two-step shape of `spherePointClass_ne_zero`. -/
theorem ne_zero_of_section {X Y : Type} [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Y] [Module ℚ Y] (r : X →ₗ[ℚ] Y) (s : Y →ₗ[ℚ] X)
    (hsec : s.comp r = LinearMap.id) {c : X} (hc : c ≠ 0) : r c ≠ 0 := by
  intro h
  apply hc
  have h2 : s (r c) = c := by
    rw [← LinearMap.comp_apply, hsec, LinearMap.id_apply]
  rw [h2, h, map_zero]

/-- **THE QUADRIC NONVANISHING FROM A READING.**  Serves GATE B (`hκne`).
At the quadric data: a rational functional on the degree-`2p` rational
singular cohomology reading `1` on the hyperplane class `κ p` proves the
class nonzero. -/
theorem kappa_ne_zero_of_reading (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p)) (p : ℕ)
    (f : RationalSingularCohomology A (2 * p) →ₗ[ℚ] ℚ) (h : f (κ p) = 1) :
    κ p ≠ 0 :=
  ne_zero_of_reading_one f (κ p) h

/-- **THE NONVANISHING GATE FROM THE READING FAMILY.**  Serves GATE B
(`hκne`, the `GSTQuadricHodgeData.lean:975` gate): a family of rational
functionals reading `1` on `κ p` at every live weight discharges the
nonvanishing gate wholesale. -/
theorem hκne_of_readings (m : ℕ) (A : AnalytificationData (quadricWorld m))
    (κ : ∀ p : ℕ, RationalSingularCohomology A (2 * p))
    (hread : ∀ p : ℕ, p ≤ 2 * m → p ≠ m →
      ∃ f : RationalSingularCohomology A (2 * p) →ₗ[ℚ] ℚ, f (κ p) = 1) :
    ∀ p : ℕ, p ≤ 2 * m → p ≠ m → κ p ≠ 0 := by
  intro p hle hne
  obtain ⟨f, hf⟩ := hread p hle hne
  exact kappa_ne_zero_of_reading m A κ p f hf

/-! ## §3 THE INDEPENDENCE ROUTE (GATE B: `hαβ`) -/

/-- **THE INDEPENDENCE-FROM-READINGS LEMMA.**  Serves GATE B (`hαβ`).  Two
classes are linearly independent when a pair of linear functionals reads
`(≠0, 0)` on `(α, β)` for the first and `≠0` on `β` for the second: the
first reading kills the `α`-coefficient, the second the `β`-coefficient.
Green pattern: `GSTSphereUnionPointClassGate.lean:114-133`
(`spherePointClass_indep`: the relation restricted to the `j`-th slice
leaves only the `j`-coefficient times the nonzero sphere class,
`smul_eq_zero` at `:131`), in the two-row shape of
`GSTQuadricHodgeData.lean:145-147` (`Fintype.linearIndependent_iff`). -/
theorem independent_of_pair_readings {X Y : Type} [AddCommGroup X] [Module ℚ X]
    [AddCommGroup Y] [Module ℚ Y] {α β : X} (f g : X →ₗ[ℚ] Y)
    (fα : f α ≠ 0) (fβ : f β = 0) (gβ : g β ≠ 0) :
    LinearIndependent ℚ ![α, β] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hv0 : (![α, β] : Fin 2 → X) 0 = α := rfl
  have hv1 : (![α, β] : Fin 2 → X) 1 = β := rfl
  have hrel : c 0 • α + c 1 • β = 0 := by
    rw [Fin.sum_univ_two, hv0, hv1] at hc
    exact hc
  have hf : f (c 0 • α + c 1 • β) = 0 := by
    rw [hrel, map_zero]
  rw [map_add, map_smul, map_smul, fβ, smul_zero, add_zero] at hf
  rcases (smul_eq_zero (R := ℚ)).mp hf with h0 | h1
  · rw [h0, zero_smul, zero_add] at hrel
    have hg : c 1 • g β = 0 := by
      have hg0 : g (c 1 • β) = 0 := by rw [← hrel, map_zero]
      rw [map_smul] at hg0
      exact hg0
    rcases (smul_eq_zero (R := ℚ)).mp hg with h1' | h2
    · intro i
      fin_cases i
      · exact h0
      · exact h1'
    · exact absurd h2 gβ
  · exact absurd h1 fα

/-- **THE QUADRIC INDEPENDENCE FROM A PAIR OF FUNCTIONALS.**  Serves GATE
B (`hαβ`, the `GSTQuadricHodgeData.lean:978` gate).  At the quadric data:
rational functionals on the middle-degree rational singular cohomology
reading `1` on `α` and `0` on `β` (the first), `1` on `β` (the second),
prove the two ruling classes linearly independent — the consuming half of
the §0 pair-functional engine (`GSTQuadricHodgeData.lean:176`). -/
theorem independent_of_pair_functionals (m : ℕ)
    (A : AnalytificationData (quadricWorld m))
    (α β : RationalSingularCohomology A (2 * m))
    (f g : RationalSingularCohomology A (2 * m) →ₗ[ℚ] ℚ)
    (hα : f α = 1) (hβ : f β = 0) (hg : g β = 1) :
    LinearIndependent ℚ ![α, β] :=
  independent_of_pair_readings f g (by rw [hα]; exact one_ne_zero) hβ
    (by rw [hg]; exact one_ne_zero)

/-- **THE PAIR-FUNCTIONAL CHARACTERIZATION OF THE MIDDLE GATE.**  Serves
GATE B (`hαβ`).  The middle gate is EQUIVALENT to the existence of a pair
of rational functionals reading `(1, 0)` / `(·, 1)`: forward is the §0
annihilator route (`exists_pair_functionals`, `GSTQuadricHodgeData.lean:176-196`,
through `exists_linearFunctional_separating_submodule`,
`GSTClassicalHodgeAtomicAnnihilator.lean:36`); backward is the reading lemma. -/
theorem independent_iff_pair_functionals {X : Type} [AddCommGroup X] [Module ℚ X]
    {α β : X} :
    LinearIndependent ℚ ![α, β] ↔
      ∃ f g : X →ₗ[ℚ] ℚ, f α = 1 ∧ f β = 0 ∧ g β = 1 := by
  constructor
  · intro h
    obtain ⟨fg, h1, h2, -, h4⟩ := exists_pair_functionals (X := X) h
    exact ⟨fg.1, fg.2, h1, h2, h4⟩
  · rintro ⟨f, g, h1, h2, h4⟩
    exact independent_of_pair_readings f g (by rw [h1]; exact one_ne_zero) h2
      (by rw [h4]; exact one_ne_zero)

/-! ## Receipts (the audit law: `#print axioms` on every theorem) -/

#print axioms GSTQuadricClassScaffold.subsingleton_zerothHomotopy_of_pathJoined
#print axioms GSTQuadricClassScaffold.mono_of_pathJoined
#print axioms GSTQuadricClassScaffold.mono₀_of_gates
#print axioms GSTQuadricClassScaffold.mono₀_of_pathConnectedSpace
#print axioms GSTQuadricClassScaffold.span_kappa_zero_eq_top
#print axioms GSTQuadricClassScaffold.ne_zero_of_map_ne_zero
#print axioms GSTQuadricClassScaffold.ne_zero_of_reading_one
#print axioms GSTQuadricClassScaffold.ne_zero_of_section
#print axioms GSTQuadricClassScaffold.kappa_ne_zero_of_reading
#print axioms GSTQuadricClassScaffold.hκne_of_readings
#print axioms GSTQuadricClassScaffold.independent_of_pair_readings
#print axioms GSTQuadricClassScaffold.independent_of_pair_functionals
#print axioms GSTQuadricClassScaffold.independent_iff_pair_functionals

end GSTQuadricClassScaffold

end -- noncomputable section
