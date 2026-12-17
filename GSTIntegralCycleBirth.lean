import GSTOwnerBottSupportLanding
import GSTCanonicalGenuineFamily

/-!
# The audit's separation counterexample (round-3, defects 1+2)
`ell • a` has the same rational span as `a` but zero modular read.
Any separation law transferring span-equality to read-equality is false.
-/

noncomputable section
namespace GSTIntegralCycleBirth
open GSTCanonicalGenuineFamily

/-- **THE AUDIT'S COUNTEREXAMPLE, PROVEN.**  Any putative separation law that
transfers rational-span equality to read equality forces every read to
vanish: `ell • a` has the same rational span as `a`, but the read of
`ell • a` is `red (ell • a) = 0`, so the law identifies `red a` with `0`. -/
theorem naive_separation_forces_read_zero
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module ℚ C]
    (red : A →+ B) (ell : ℕ) (hell : 0 < ell)
    (hB : ∀ b : B, (ell:ℤ) • b = 0) (iota : A →+ C)
    (hread : ∀ a b : A, Submodule.span ℚ {iota a} = Submodule.span ℚ {iota b} →
      red a = red b) :
    ∀ a : A, red a = 0 := by
  intro a
  -- THE RATIONALIZATION BRIDGE: through `iota` the integer scaling is a
  -- rational scaling (`Int.cast_smul_eq_zsmul`, the same bridge as in
  -- `GSTChartExactnessFiniteWorld.rational_source_read_vanishes`), so on
  -- the rational side `ell` acts as the nonzero scalar `((ell : ℤ) : ℚ)`.
  have hiota : iota ((ell:ℤ) • a) = ((ell:ℤ) : ℚ) • iota a := by
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
  have hE : ((ell:ℤ) : ℚ) ≠ 0 := by
    rw [Int.cast_natCast]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hell)
  -- SPAN PRESERVATION (the span half of the counterexample): the
  -- `ell`-scaled cycle has the same rational span as the original one,
  -- because `ell ≠ 0` is a unit in characteristic zero.  Both inclusions
  -- are closed by explicit span-singleton witnesses.
  have key : red ((ell:ℤ) • a) = red a := hread _ _ (by
    ext z
    constructor
    · intro hz
      rw [Submodule.mem_span_singleton] at hz ⊢
      obtain ⟨q, hq⟩ := hz
      rw [hiota] at hq
      refine ⟨q * ((ell:ℤ) : ℚ), ?_⟩
      rw [← smul_smul]
      exact hq
    · intro hz
      rw [Submodule.mem_span_singleton] at hz ⊢
      obtain ⟨q, hq⟩ := hz
      refine ⟨q * (((ell:ℤ) : ℚ))⁻¹, ?_⟩
      rw [hiota, smul_smul, mul_assoc, inv_mul_cancel₀ hE, mul_one]
      exact hq)
  -- READ ANNIHILATION (the read half of the counterexample): additivity
  -- turns the integer scaling into an integer scalar on the read side,
  -- and `ell`-torsion kills it.
  have zero' : red ((ell:ℤ) • a) = 0 := by
    rw [map_zsmul, hB]
  rw [← key, zero']

/-! ## The integral cycle lattice and its layer ledger (task R-2b)

The counterexample above killed every putative law that transfers
rational-span EQUALITY to read equality.  The producer layer below survives
it: an integral cycle lattice welded to the corpus's genuine scheme carrier
`V : SmoothProjectiveComplexScheme` and its native rational
codimension-`p` cycle group `codimensionCycles V.X p`
(`GSTGeometricRealizationStage2D.lean:42`), with every coefficient layer kept
distinct (SHARED-BRIEF §2, audit DEFECT 1). -/

open GSTProjectiveOverC GSTGeometricRealizationStage2D

/-- **THE INTEGRAL CYCLE LATTICE.**  The coefficient-layer data of one
integral cycle producer, over the genuine scheme carrier
`V : SmoothProjectiveComplexScheme` (the family carrier of
`GSTCanonicalGenuineFamily`) and its native rational codimension-`p` cycle
group.

THE LAYER LEDGER (which layer carries which coefficients):

* `Λ` — INTEGRAL: actual cycles, `AddCommGroup` only; no `Module ℚ`
  structure ever enters this layer, and actual cycles are combined with
  integer coefficients only;
* `B` — the finite-coefficient read space (`= H^k(X, F_ell)` in the owner's
  doctrine), an `ell`-torsion additive group (`hB`), never a ℚ-module;
* `T` — the torsion Bockstein charge group, `ell`-torsion (`hT`);
* `F` — the residual target of the read `r`, additive only;
* rational classes appear ONLY through the landing
  `iota : Λ →+ codimensionCycles V.X p`: the rational class of an actual
  cycle is an OUTPUT of the lattice, read through the integral coordinate
  map `P` by the weld `hweld` — never a rationalization of the source.

THE NAMED INPUTS (genuine hypothesis gates, never proved here): `hexact`
(the integral-lifting exactness) and — in the repaired newness theory of the
next section — `hsep_sat`, `hreadspan`, `hsatRead`. -/
structure IntegralCycleLattice (V : SmoothProjectiveComplexScheme)
    (p ell c : ℕ) [Fact ell.Prime] where
  /-- The integral cycle lattice: actual cycles, an additive group only (no ℚ). -/
  Λ : Type*
  /-- `Λ` carries its additive group structure. -/
  [instΛ : AddCommGroup Λ]
  /-- The landing: the rational cycle class of an actual cycle (the only rational layer). -/
  iota : Λ →+ codimensionCycles V.X p
  /-- The finite-coefficient read space (e.g. `H^k(X, F_ell)`). -/
  B : Type*
  /-- `B` carries its additive group structure. -/
  [instB : AddCommGroup B]
  /-- Reading happens in characteristic `ell`: every read class is `ell`-torsion. -/
  hB : ∀ b : B, (ell : ℤ) • b = 0
  /-- The torsion Bockstein charge group. -/
  T : Type*
  /-- `T` carries its additive group structure. -/
  [instT : AddCommGroup T]
  /-- Charging happens in characteristic `ell`: every charge is `ell`-torsion. -/
  hT : ∀ t : T, (ell : ℤ) • t = 0
  /-- The residual target of the read. -/
  F : Type*
  /-- `F` carries its additive group structure. -/
  [instF : AddCommGroup F]
  /-- An actual cycle is read as a finite-coefficient class. -/
  red : Λ →+ B
  /-- The residual read of a finite-coefficient class. -/
  r : B →+ F
  /-- The torsion Bockstein charge of a finite-coefficient class. -/
  delta : B →+ T
  /-- Actual cycles carry no charge. -/
  hzero : ∀ a : Λ, delta (red a) = 0
  /-- NAMED INPUT: every uncharged read class is the read of an actual cycle. -/
  hexact : ∀ b : B, delta b = 0 → ∃ a : Λ, red a = b
  /-- The integral coordinate read of a rational cycle class (`c` coordinates). -/
  P : codimensionCycles V.X p →+ (Fin c → ℤ)
  /-- The integral coordinate read of a finite-coefficient class. -/
  coordOfRead : B →+ (Fin c → ℤ)
  /-- The weld: a cycle's class coordinates equal the coordinate read of its read. -/
  hweld : ∀ a : Λ, P (iota a) = coordOfRead (red a)

variable {V : SmoothProjectiveComplexScheme} {p ell c : ℕ} [Fact ell.Prime]

/-- The instance fields of `IntegralCycleLattice` only scope the structure's
own field types: their projections take the lattice as an explicit argument,
so typeclass synthesis cannot see them at use sites (`L.F →+ L.B`, `0 : L.T`,
`q • y`).  Each layer's additive group structure is therefore re-exported as
a standalone instance indexed by the lattice itself — the exact device of
`GSTIntegralHandoffBridge` (`GSTIntegralHandoffBridge.lean:89-99`). -/
instance latticeLambdaAddCommGroup (L : IntegralCycleLattice V p ell c) :
    AddCommGroup L.Λ :=
  L.instΛ

/-- Layer re-export: the read space's additive group. -/
instance latticeBAddCommGroup (L : IntegralCycleLattice V p ell c) :
    AddCommGroup L.B :=
  L.instB

/-- Layer re-export: the charge group's additive group. -/
instance latticeTAddCommGroup (L : IntegralCycleLattice V p ell c) :
    AddCommGroup L.T :=
  L.instT

/-- Layer re-export: the residual target's additive group. -/
instance latticeFAddCommGroup (L : IntegralCycleLattice V p ell c) :
    AddCommGroup L.F :=
  L.instF

/-! ## The integral cycle birth -/

/-- **INTEGRAL CYCLE BIRTH — the producer law on the integral lattice.**
If `s` is a section of the residual read and `x` is a charge-free direction
(`L.delta (s x) = 0`), then an actual integral cycle `a : L.Λ` is born whose
read is the section value, whose Bockstein charge vanishes, and whose
welded integral coordinates match the coordinate read of the section value.
This is the integral port of the owner's recycling law
`GSTOwnerBottSupportLanding.charge_kernel_has_integral_reads`
(Landing:465-472) and `GSTIntegralHandoffBridge.chart_weld`
(Bridge:108-113): only the NAMED INPUT `hexact` and the charge law `hzero`
are consumed here (the section law is the batch interface below) — no ℚ
structure ever touches the source lattice. -/
theorem integral_cycle_birth
    (L : IntegralCycleLattice V p ell c)
    (s : L.F →+ L.B) (hsection : ∀ x, L.r (s x) = x)
    (x : L.F) (hx : L.delta (s x) = 0) :
    ∃ a : L.Λ, L.red a = s x ∧ L.delta (L.red a) = 0 ∧
      L.P (L.iota a) = L.coordOfRead (s x) := by
  obtain ⟨a, ha⟩ := L.hexact (s x) hx
  exact ⟨a, ha, L.hzero a, by rw [L.hweld a, ha]⟩

/-! ## The repaired newness law

`GSTRecycledCycleBirth.new_cycle_not_in_old_span` (round 2) consumed ONE
span-transfer law `hsep`: rational membership of the class transfers to
integral membership of the read.  A single law of that shape is refuted by
the counterexample above (a nonzero multiple of a cycle kills the read
while preserving the rational span).  The repair replaces it by THREE named
saturation laws on the old subgroup `Λold : AddSubgroup L.Λ`, each a genuine
hypothesis gate, none of which rationalizes any source layer:

* `hsep_sat` — integral saturation: if the rational class of `a` lies in
  the rational span of the old classes (`Set.range` over `Λold.carrier`,
  through the subgroup coercion), then some NONZERO integer multiple of
  `a` is integrally old (`q • a ∈ Λold`);
* `hreadspan` — read continuity: the read of an old cycle lies in the
  integral span of the old reads;
* `hsatRead` — read saturation: if a nonzero integer multiple of a read
  class lies in the integral span of the old reads, then so does the read
  class itself.

The newness conclusion follows by contraposition through the three laws,
and the refuted naive transfer law is never used. -/
section RepairedNewness

/-- **NEW INTEGRAL CYCLE, NOT IN THE OLD RATIONAL SPAN (repaired law).**
If the read of `a` avoids the integral span of the old reads, then the
rational class of `a` avoids the rational span of the old classes.  Proof
by contraposition: rational membership gives a nonzero multiple
`q • a ∈ Λold` (`hsep_sat`); its read is an old read (`hreadspan`), i.e.
`q • L.red a` lies in the old read span (`map_zsmul`); read saturation
(`hsatRead`) then forces `L.red a` into the old read span — the
contradiction. -/
theorem new_integral_cycle_not_in_old_span
    (L : IntegralCycleLattice V p ell c)
    (Λold : AddSubgroup L.Λ)
    (hsep_sat : ∀ a : L.Λ, L.iota a ∈
        Submodule.span ℚ (Set.range (fun o : ↥(Λold.carrier) => L.iota (o : L.Λ))) →
      ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ Λold)
    (hreadspan : ∀ a : L.Λ, a ∈ Λold → L.red a ∈
        Submodule.span ℤ (Set.range (fun o : ↥(Λold.carrier) => L.red (o : L.Λ))))
    (hsatRead : ∀ y : L.B, (∃ q : ℤ, q ≠ 0 ∧ q • y ∈
        Submodule.span ℤ (Set.range (fun o : ↥(Λold.carrier) => L.red (o : L.Λ)))) →
      y ∈ Submodule.span ℤ (Set.range (fun o : ↥(Λold.carrier) => L.red (o : L.Λ))))
    {a : L.Λ}
    (hnew : L.red a ∉
        Submodule.span ℤ (Set.range (fun o : ↥(Λold.carrier) => L.red (o : L.Λ)))) :
    L.iota a ∉
      Submodule.span ℚ (Set.range (fun o : ↥(Λold.carrier) => L.iota (o : L.Λ))) := by
  intro hmem
  obtain ⟨q, hq, hqa⟩ := hsep_sat a hmem
  have h1 : q • L.red a ∈
      Submodule.span ℤ (Set.range (fun o : ↥(Λold.carrier) => L.red (o : L.Λ))) := by
    have h2 := hreadspan (q • a) hqa
    rwa [map_zsmul] at h2
  exact absurd (hsatRead (L.red a) ⟨q, hq, h1⟩) hnew

end RepairedNewness

/-! ## The batch form: `k` charge-free directions, `k` born sources -/

/-- **INTEGRAL BATCH BIRTH.**  From a finite family `dir : Fin k → L.F` of
charge-free directions (each section value `s (dir j)` uncharged), a family
`A : Fin k → L.Λ` of actual integral cycles is born, pointwise by
`integral_cycle_birth`, each carrying its read realization, its vanishing
Bockstein charge and its welded coordinates; and if each direction's section
value avoids the integral span of the old reads, then each born cycle's
rational class avoids the rational span of the old classes — pointwise
newness by the repaired law `new_integral_cycle_not_in_old_span`. -/
theorem integral_batch_birth {k : ℕ}
    (L : IntegralCycleLattice V p ell c)
    (Λold : AddSubgroup L.Λ)
    (hsep_sat : ∀ a : L.Λ, L.iota a ∈
        Submodule.span ℚ (Set.range (fun o : ↥(Λold.carrier) => L.iota (o : L.Λ))) →
      ∃ q : ℤ, q ≠ 0 ∧ q • a ∈ Λold)
    (hreadspan : ∀ a : L.Λ, a ∈ Λold → L.red a ∈
        Submodule.span ℤ (Set.range (fun o : ↥(Λold.carrier) => L.red (o : L.Λ))))
    (hsatRead : ∀ y : L.B, (∃ q : ℤ, q ≠ 0 ∧ q • y ∈
        Submodule.span ℤ (Set.range (fun o : ↥(Λold.carrier) => L.red (o : L.Λ)))) →
      y ∈ Submodule.span ℤ (Set.range (fun o : ↥(Λold.carrier) => L.red (o : L.Λ))))
    (s : L.F →+ L.B) (hsection : ∀ x, L.r (s x) = x)
    (dir : Fin k → L.F) (hfree : ∀ j, L.delta (s (dir j)) = 0)
    (hnew : ∀ j, s (dir j) ∉
        Submodule.span ℤ (Set.range (fun o : ↥(Λold.carrier) => L.red (o : L.Λ)))) :
    ∃ A : Fin k → L.Λ, ∀ j : Fin k,
      L.red (A j) = s (dir j) ∧
      L.delta (L.red (A j)) = 0 ∧
      L.P (L.iota (A j)) = L.coordOfRead (s (dir j)) ∧
      L.iota (A j) ∉
        Submodule.span ℚ (Set.range (fun o : ↥(Λold.carrier) => L.iota (o : L.Λ))) := by
  -- Pointwise birth: one integral source per charge-free direction.
  have hborn : ∀ j : Fin k, ∃ a : L.Λ, L.red a = s (dir j) ∧
      L.delta (L.red a) = 0 ∧ L.P (L.iota a) = L.coordOfRead (s (dir j)) :=
    fun j => integral_cycle_birth L s hsection (dir j) (hfree j)
  choose A hA using hborn
  refine ⟨A, fun j => ?_⟩
  obtain ⟨hA1, hA2, hA3⟩ := hA j
  have hnew' : L.red (A j) ∉
      Submodule.span ℤ (Set.range (fun o : ↥(Λold.carrier) => L.red (o : L.Λ))) := by
    rw [hA1]
    exact hnew j
  exact ⟨hA1, hA2, hA3,
    new_integral_cycle_not_in_old_span L Λold hsep_sat hreadspan hsatRead hnew'⟩

/-! ## Receipts -/

#check @naive_separation_forces_read_zero
#check @IntegralCycleLattice
#check @latticeLambdaAddCommGroup
#check @latticeBAddCommGroup
#check @latticeTAddCommGroup
#check @latticeFAddCommGroup
#check @integral_cycle_birth
#check @new_integral_cycle_not_in_old_span
#check @integral_batch_birth

#print axioms naive_separation_forces_read_zero
#print axioms latticeLambdaAddCommGroup
#print axioms latticeBAddCommGroup
#print axioms latticeTAddCommGroup
#print axioms latticeFAddCommGroup
#print axioms integral_cycle_birth
#print axioms new_integral_cycle_not_in_old_span
#print axioms integral_batch_birth

end GSTIntegralCycleBirth
end -- noncomputable section
