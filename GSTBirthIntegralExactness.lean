/-
Copyright (c) 2026. The HC-PROOF owner's GST hypothesis program.
-/
import GSTGeometricTargetSpaceExtension
import GSTRecursiveDFoldSource
import Mathlib.Algebra.Module.NatInt

/-!
# R6-B01 — BIRTH FILTRATION INTEGRAL EXACTNESS: the D-fold lattices P n
versus the ℚ-span mirror

ROUND-5 Task 2, row 1.  The landed extension
(`GSTGeometricTargetSpaceExtension`, commit `8bd54c9`) built the
birth-marked filtration `birthFiltration` as the ℚ-span of the scheduled
D-fold mints of the extension's permanent packet, and its honesty ledger
recorded — as the named open front — that the mirror is only the
ℚ-reflection of the owner's ℤ-span produced-cycle lattices
`P n` (`GSTRecursiveDFoldSource.FoldSourceState`), with no integral
layers constructed inside the filtration.  This module performs that
construction and proves the exact compatibility.

## The ledger of this module

* `integralBirthLattice` — **THE D-FOLD LATTICE LAYERS**: for every depth
  `n`, the ℤ-span (`Submodule ℤ A`) of the native cycles minted from the
  extension's permanent packet by the first `n` scheduled folds — the
  owner's produced-cycle lattices `P n` of `GSTRecursiveDFoldSource`,
  constructed INSIDE the birth filtration, at every extension, program,
  schedule and depth.
* `integralBirthLattice_mono` / `birth_mem_integralBirthLattice` /
  `run_terminal_integral_graded` — the lattice twins of the extension's own
  `birthFiltration_mono` / `birth_mem_birthFiltration` /
  `run_terminal_birth_graded`: produced cycles accumulate; every scheduled
  mint is marked; the D-fold run reads the permanent packet at every depth
  (`wave_mints_from_permanent_packet`, reused) and lands in the depth-`N`
  integral lattice.
* `integral_lattice_le_mirror` — **COMPATIBILITY DIRECTION 1**: the
  integral lattice sits in the ℚ-span mirror — no produced cycle is lost
  by the mirror (span induction over ℤ, the integer scalar entering the
  mirror through the owner's coefficient bridge
  `Int.cast_smul_eq_zsmul`, the same bridge as
  `GSTIntegralChargeRecycling.zmod_smul_eq_intCast`).
* `mirror_eq_rational_envelope` — **THE INTEGRAL EXACTNESS (the kill)**:
  the ℚ-span mirror the extension carries IS the rational envelope of the
  integral lattice layer — `Submodule.span ℚ ↑(lattice n) = birthFiltration n`
  at every depth.  Together with direction 1: no phantom mirror elements
  (each mirror element is a rational combination of integral produced
  cycles), no lost produced cycles (each produced cycle lands in the
  mirror).  This closes the honesty-ledger line of the extension: the
  mirror is now CONSTRUCTED as the rationalization of the owner's ℤ-span
  lattices, not merely asserted to mirror them in shape.
* `ofShadowRead` — **THE SHADOW SEAM'S WITNESS**: every read vector `b`
  re-addresses the extension — the landed all-active enrichment
  (`enrichWithCarry`) with the extension's stage, shape, hole packet,
  exotic window, residual reserve, permanent packet and wave kept VERBATIM
  (the labeled-carrier realization is zeroed, the `ofCore` idiom).  The
  witness's shadow is `b`, its packet is `e.packet`, its integral lattice
  layers are `e`'s definitionally.
* `extension_shadow_surjective_over_lattice` — **THE SHADOW-SURJECTIVITY
  SEAM**: every read vector is the shadow of an extension CARRYING the
  same permanent packet and hence the same integral birth lattices at
  every depth — the landed `extension_shadow_surjective`, strengthened
  over the lattice: the shadow reads never exclude the integral layers.
* `extension_carry_stays_free_over_lattice` — **THE CARRY-FREEDOM SEAM**:
  two extensions with identical shadows, identical permanent packets and
  identical integral lattice layers at every depth, but distinct carries —
  the landed `extension_carry_stays_free`, lifted over the lattice: no
  lattice law regenerates or pins the carry; it stays a free coordinate
  over the whole integral structure.
* `foldSourceState` (+ `foldSourceState_P`, `recycled_sector_reads`) —
  **THE FOLD-SOURCE-STATE CLOSURE**: the integral birth lattices ARE the
  owner's `FoldSourceState.P` layers: a full
  `GSTRecursiveDFoldSource.FoldSourceState A B T` whose `P n` is the
  integral birth lattice, with `red` the program's class map, and the
  Bockstein charge, the recycled sector and the fold alternative carried
  OPENLY as the geometric inputs the corpus itself declares them to be
  (`GSTRecursiveDFoldSource.lean:22-26`); `recycled_sector_reads` runs the
  owner's own kernel-green `charge_free_sector_reads` on the instance —
  recycling never leaves the produced lattice.

## Honesty ledger (not claimed)

The STRICTNESS of the lattice layers (a step minting a cycle outside the
previous lattice) is the owner's fold alternative — a geometric input, as
the corpus declares (`hstep`), never a theorem here; `hexact` is the
abstract program's integral-exactness input, carried as a named parameter
(the extension's ledger records that an abstract program does not carry
it — it enters openly, it is not assumed away silently); no seven-axis
regeneration law is imposed; the shadow is still not a homomorphism (the
landing square, not a factorization); `toCore` still not injective; no
Betti-side envelope is claimed for `cl`.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms.
Every consumed name is verified against the kernel-green corpus at
`f10a30f` or the pinned Mathlib source at `research/pin/mathlib-51e6992`,
pinned by file:line in the strike notes.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricTargetSpace
open GSTGeometricTargetSpaceExtension
open GSTPersistentDFold
open GSTPermanentGeometryReserve
open GSTNativeCodimensionCyclePresentation

namespace GSTBirthIntegralExactness

/-! ## §1 The D-fold integral lattice layers inside the birth filtration -/

/-- **THE D-FOLD LATTICE LAYERS `P n` INSIDE THE BIRTH FILTRATION**: the
ℤ-span of the native cycles minted from the extension's permanent packet
by the first `n` scheduled folds — the integral twin of the extension's
`birthFiltration` (same mint set, ℤ coefficients), the target-side form
of the owner's produced-cycle lattices `GSTRecursiveDFoldSource.FoldSourceState.P`.
Integral on the source side only: `A` keeps its `AddCommGroup` /
`Module ℤ` structure; rational coefficients live on the mirror side. -/
def integralBirthLattice {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {cl : A →ₗ[ℚ] B}
    (P : GSTPersistentDFold.Program GSTPermanentGeometryReserve.Address
      GSTPermanentGeometryReserve.Address A B cl)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (e : GeometricTargetExtension P V p ell)
    (schedule : ℕ → GSTPermanentGeometryReserve.Address) :
    ℕ → Submodule ℤ A :=
  fun n => Submodule.span ℤ
    {y : A | ∃ k : ℕ, k < n ∧ y = P.birth (schedule k) e.packet}

/-- **THE LATTICE IS MONOTONE** — the integral twin of
`birthFiltration_mono` and the owner's `FoldSourceState.hPmono`:
produced cycles accumulate. -/
theorem integralBirthLattice_mono {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {cl : A →ₗ[ℚ] B}
    (P : GSTPersistentDFold.Program GSTPermanentGeometryReserve.Address
      GSTPermanentGeometryReserve.Address A B cl)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (e : GeometricTargetExtension P V p ell)
    (schedule : ℕ → GSTPermanentGeometryReserve.Address) (n : ℕ) :
    integralBirthLattice P V p ell e schedule n
      ≤ integralBirthLattice P V p ell e schedule (n + 1) := by
  apply Submodule.span_mono
  rintro x ⟨k, hk, rfl⟩
  exact ⟨k, by omega, rfl⟩

/-- **EVERY SCHEDULED MINT IS MARKED** — the integral twin of
`birth_mem_birthFiltration`: a birth from a fold before depth `n` lies in
the depth-`n` integral lattice. -/
theorem birth_mem_integralBirthLattice {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {cl : A →ₗ[ℚ] B}
    (P : GSTPersistentDFold.Program GSTPermanentGeometryReserve.Address
      GSTPermanentGeometryReserve.Address A B cl)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (e : GeometricTargetExtension P V p ell)
    (schedule : ℕ → GSTPermanentGeometryReserve.Address) (k n : ℕ) (hk : k < n) :
    P.birth (schedule k) e.packet
      ∈ integralBirthLattice P V p ell e schedule n := by
  apply Submodule.subset_span
  exact ⟨k, hk, rfl⟩

/-- **THE RUN IS GRADED BY THE INTEGRAL LATTICE** — the integral twin of
`run_terminal_birth_graded`: at depth `N` the run's reserve is still the
permanent packet (the owner's fold-stability, reused verbatim through the
extension's `wave_mints_from_permanent_packet`), so every mint scheduled
before depth `N` lands in the depth-`N` integral lattice. -/
theorem run_terminal_integral_graded {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {cl : A →ₗ[ℚ] B}
    (P : GSTPersistentDFold.Program GSTPermanentGeometryReserve.Address
      GSTPermanentGeometryReserve.Address A B cl)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (e : GeometricTargetExtension P V p ell)
    (schedule : ℕ → GSTPermanentGeometryReserve.Address) (N k : ℕ) (hk : k < N) :
    P.birth (schedule k) (P.nativeRun schedule e.wave N).1
      ∈ integralBirthLattice P V p ell e schedule N := by
  rw [wave_mints_from_permanent_packet P V p ell e schedule N]
  exact birth_mem_integralBirthLattice P V p ell e schedule k N hk

/-! ## §2 The integral exactness: the lattice versus the ℚ-span mirror -/

/-- **COMPATIBILITY DIRECTION 1 — NO PRODUCED CYCLE IS LOST**: every
integral lattice element is a mirror element.  The ℤ-span of the
scheduled mints sits inside the ℚ-span mirror: span induction over ℤ,
each mint already marked in the mirror by the extension's own
`birth_mem_birthFiltration`, the integer scalar entering through the
owner's coefficient bridge `Int.cast_smul_eq_zsmul`
(`Mathlib/Algebra/Module/NatInt.lean`; the same bridge as
`GSTIntegralChargeRecycling.zmod_smul_eq_intCast`). -/
theorem integral_lattice_le_mirror {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {cl : A →ₗ[ℚ] B}
    (P : GSTPersistentDFold.Program GSTPermanentGeometryReserve.Address
      GSTPermanentGeometryReserve.Address A B cl)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (e : GeometricTargetExtension P V p ell)
    (schedule : ℕ → GSTPermanentGeometryReserve.Address) (n : ℕ) (x : A)
    (hx : x ∈ integralBirthLattice P V p ell e schedule n) :
    x ∈ birthFiltration P V p ell e schedule n := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro y ⟨k, hk, rfl⟩
    exact birth_mem_birthFiltration P V p ell e schedule k n hk
  · exact Submodule.zero_mem _
  · intro y z _ _ hy hz
    exact (birthFiltration P V p ell e schedule n).add_mem hy hz
  · intro a y _ hy
    have hq : (a : ℚ) • y ∈ birthFiltration P V p ell e schedule n :=
      (birthFiltration P V p ell e schedule n).smul_mem _ hy
    have hb : (a : ℚ) • y = a • y := Int.cast_smul_eq_zsmul ..
    rw [hb] at hq
    exact hq

/-- **THE INTEGRAL EXACTNESS — THE ℚ-SPAN MIRROR IS THE RATIONAL ENVELOPE
OF THE D-FOLD LATTICE**: at every depth, the birth-marked filtration the
extension carries is EXACTLY the ℚ-span of the integral lattice layer.
With `integral_lattice_le_mirror` this is the full compatibility: no
phantom mirror elements (each mirror element is a rational combination of
integral produced cycles), no lost produced cycles (the lattice sits in
the mirror).  The mirror is CONSTRUCTED as the rationalization of the
owner's ℤ-span lattices `P n` — the honesty-ledger line of the extension
(`birthFiltration` was "the ℚ-span mirror of the owner's ℤ-span lattices
`P n`") is discharged as a theorem. -/
theorem mirror_eq_rational_envelope {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {cl : A →ₗ[ℚ] B}
    (P : GSTPersistentDFold.Program GSTPermanentGeometryReserve.Address
      GSTPermanentGeometryReserve.Address A B cl)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (e : GeometricTargetExtension P V p ell)
    (schedule : ℕ → GSTPermanentGeometryReserve.Address) (n : ℕ) :
    Submodule.span ℚ (integralBirthLattice P V p ell e schedule n : Set A)
      = birthFiltration P V p ell e schedule n := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro x hx
    exact SetLike.mem_coe.mpr
      (integral_lattice_le_mirror P V p ell e schedule n x
        (SetLike.mem_coe.mp hx))
  · refine Submodule.span_mono ?_
    rintro x ⟨k, hk, rfl⟩
    exact SetLike.mem_coe.mpr
      (birth_mem_integralBirthLattice P V p ell e schedule k n hk)

/-! ## §3 The shadow seam: the extension_shadow_* laws over the lattice -/

/-- **THE SHADOW-WITNESS ENRICHMENT OVER THE LATTICE**: re-address the
extension to the read vector `b` — the landed all-active canonical
enrichment `enrichWithCarry` on the core, the extension's stage, shape,
hole packet, exotic window, residual reserve, PERMANENT PACKET and wave
kept VERBATIM (the labeled-carrier realization is zeroed exactly as the
extension's own `ofCoreWithResidual` idiom does, so the channel gate law
discharges at none).  The witness carries `e`'s integral lattice layers
definitionally: its packet is `e.packet` and the layers are spans of
births of the packet. -/
def ofShadowRead {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {cl : A →ₗ[ℚ] B}
    (P : GSTPersistentDFold.Program GSTPermanentGeometryReserve.Address
      GSTPermanentGeometryReserve.Address A B cl)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (e : GeometricTargetExtension P V p ell) (k : ℕ) (hk : k < 4)
    (b : CodimensionPoint V.X p →₀ ZMod ell) :
    GeometricTargetExtension P V p ell where
  core := enrichWithCarry V p ell k hk b
  chart := coreChart V p ell (enrichWithCarry V p ell k hk b)
  stage := e.stage
  shape := e.shape
  gate := fun _ => (0 : ℚ)
  holes := e.holes
  labelCarrier := fun _ => (Option.none : Option (CodimensionPoint V.X p))
  labelAddress := e.labelAddress
  depth := e.depth
  exotic := e.exotic
  residual := e.residual
  packet := e.packet
  wave := e.wave
  hchartZ := fun _ => rfl
  hchartY := fun _ => rfl
  hchartY' := fun _ => rfl
  hstage := e.hstage
  hnav := by
    intro i x hx
    cases hx
  hpacket := e.hpacket
  hexotic := e.hexotic
  hwave := e.hwave

/-- The witness's shadow is the read vector — the landed
`shadow_enrichWithCarry` receipt, on the witness. -/
theorem ofShadowRead_shadow {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {cl : A →ₗ[ℚ] B}
    (P : GSTPersistentDFold.Program GSTPermanentGeometryReserve.Address
      GSTPermanentGeometryReserve.Address A B cl)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (e : GeometricTargetExtension P V p ell) (k : ℕ) (hk : k < 4)
    (b : CodimensionPoint V.X p →₀ ZMod ell) :
    shadow V p ell (toCore P V p ell (ofShadowRead P V p ell e k hk b)) = b :=
  rfl

/-- The witness keeps the permanent packet verbatim. -/
theorem ofShadowRead_packet {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {cl : A →ₗ[ℚ] B}
    (P : GSTPersistentDFold.Program GSTPermanentGeometryReserve.Address
      GSTPermanentGeometryReserve.Address A B cl)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (e : GeometricTargetExtension P V p ell) (k : ℕ) (hk : k < 4)
    (b : CodimensionPoint V.X p →₀ ZMod ell) :
    (ofShadowRead P V p ell e k hk b).packet = e.packet :=
  rfl

/-- The witness keeps the D-fold wave state verbatim. -/
theorem ofShadowRead_wave {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {cl : A →ₗ[ℚ] B}
    (P : GSTPersistentDFold.Program GSTPermanentGeometryReserve.Address
      GSTPermanentGeometryReserve.Address A B cl)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (e : GeometricTargetExtension P V p ell) (k : ℕ) (hk : k < 4)
    (b : CodimensionPoint V.X p →₀ ZMod ell) :
    (ofShadowRead P V p ell e k hk b).wave = e.wave :=
  rfl

/-- The witness keeps every integral lattice layer verbatim — the layers
are spans of births of the packet, and the packet is kept. -/
theorem ofShadowRead_integralBirthLattice {A B : Type*} [AddCommGroup A]
    [Module ℚ A] [AddCommGroup B] [Module ℚ B] {cl : A →ₗ[ℚ] B}
    (P : GSTPersistentDFold.Program GSTPermanentGeometryReserve.Address
      GSTPermanentGeometryReserve.Address A B cl)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (e : GeometricTargetExtension P V p ell) (k : ℕ) (hk : k < 4)
    (b : CodimensionPoint V.X p →₀ ZMod ell)
    (schedule : ℕ → GSTPermanentGeometryReserve.Address) (n : ℕ) :
    integralBirthLattice P V p ell (ofShadowRead P V p ell e k hk b) schedule n
      = integralBirthLattice P V p ell e schedule n :=
  rfl

/-- **THE SHADOW-SURJECTIVITY SEAM, LATTICE-CARRIED**: every read vector
is the shadow of an extension carrying the SAME permanent packet and
hence the SAME integral birth lattice at every depth — the landed
`extension_shadow_surjective`, strengthened over the integral lattice.
CONSTRUCTED through the canonical enrichment (never through source
completeness): the shadow reads exclude no integral structure. -/
theorem extension_shadow_surjective_over_lattice {A B : Type*} [AddCommGroup A]
    [Module ℚ A] [AddCommGroup B] [Module ℚ B] {cl : A →ₗ[ℚ] B}
    (P : GSTPersistentDFold.Program GSTPermanentGeometryReserve.Address
      GSTPermanentGeometryReserve.Address A B cl)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (e : GeometricTargetExtension P V p ell)
    (b : CodimensionPoint V.X p →₀ ZMod ell) :
    ∃ e' : GeometricTargetExtension P V p ell,
      shadow V p ell (toCore P V p ell e') = b ∧
      e'.packet = e.packet ∧
      ∀ (schedule : ℕ → GSTPermanentGeometryReserve.Address) (n : ℕ),
        integralBirthLattice P V p ell e' schedule n
          = integralBirthLattice P V p ell e schedule n :=
  ⟨ofShadowRead P V p ell e 0 GSTGeometricTargetSpace.zero_lt_four b, rfl, rfl, fun _ _ => rfl⟩

/-- **THE CARRY STAYS FREE OVER THE LATTICE**: two extensions with
IDENTICAL shadows, IDENTICAL permanent packets and IDENTICAL integral
lattice layers at every depth, but DISTINCT carry coordinates — the landed
`extension_carry_stays_free`, lifted over the integral structure: no
lattice law regenerates or pins the carry; it remains a free coordinate
of the target over the whole produced-cycle lattice. -/
theorem extension_carry_stays_free_over_lattice {A B : Type*} [AddCommGroup A]
    [Module ℚ A] [AddCommGroup B] [Module ℚ B] {cl : A →ₗ[ℚ] B}
    (P : GSTPersistentDFold.Program GSTPermanentGeometryReserve.Address
      GSTPermanentGeometryReserve.Address A B cl)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (e : GeometricTargetExtension P V p ell)
    (b : CodimensionPoint V.X p →₀ ZMod ell)
    (c : CodimensionPoint V.X p) :
    ∃ e₀ e₁ : GeometricTargetExtension P V p ell,
      shadow V p ell (toCore P V p ell e₀)
        = shadow V p ell (toCore P V p ell e₁) ∧
      e₀.core.carry c ≠ e₁.core.carry c ∧
      e₀.packet = e₁.packet ∧
      ∀ (schedule : ℕ → GSTPermanentGeometryReserve.Address) (n : ℕ),
        integralBirthLattice P V p ell e₀ schedule n
          = integralBirthLattice P V p ell e₁ schedule n := by
  refine ⟨ofShadowRead P V p ell e 0 GSTGeometricTargetSpace.zero_lt_four b,
    ofShadowRead P V p ell e 1 one_lt_four b, rfl, ?_, rfl, fun _ _ => rfl⟩
  intro h
  have h01 : (0 : ℕ) = 1 := h
  omega

/-! ## §4 The FoldSourceState closure: the owner's produced-cycle lattices -/

/-- **THE FOLD-SOURCE-STATE CLOSURE**: the integral birth lattices ARE
the owner's `GSTRecursiveDFoldSource.FoldSourceState.P` layers.  The
read is the program's own class map (`cl` as an additive read); the
Bockstein charge `delta`, the recycled sector `K` and the fold
alternative `hstep` are carried OPENLY as the geometric inputs the
corpus itself declares them to be (`GSTRecursiveDFoldSource.lean:22-26`,
`hstep` is "the geometric input of the recursive D-fold source
construction, not a proved theorem"); `hexact` is the abstract program's
integral-exactness input, named as a parameter — the exactness of `red`
never consults the charge at the constructed lattice (this module's
envelope law). -/
def foldSourceState {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {cl : A →ₗ[ℚ] B}
    (P : GSTPersistentDFold.Program GSTPermanentGeometryReserve.Address
      GSTPermanentGeometryReserve.Address A B cl)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (e : GeometricTargetExtension P V p ell)
    (schedule : ℕ → GSTPermanentGeometryReserve.Address)
    (T : Type*) [AddCommGroup T]
    (delta : B →+ T)
    (hzero : ∀ a : A, delta (cl a) = 0)
    (hexact : ∀ b : B, delta b = 0 → ∃ a : A, cl a = b)
    (K : ℕ → Submodule ℤ B)
    (hKmono : ∀ n : ℕ, K n ≤ K (n + 1))
    (hKfree : ∀ n : ℕ, ∀ b ∈ K n, delta b = 0)
    (hstep : ∀ n : ℕ,
      (∃ a : A, a ∈ integralBirthLattice P V p ell e schedule (n + 1)
        ∧ a ∉ integralBirthLattice P V p ell e schedule n)
      ∨ (∃ b : B, b ∈ K (n + 1) ∧ b ∉ K n)) :
    GSTRecursiveDFoldSource.FoldSourceState A B T where
  red := cl.toAddMonoidHom
  delta := delta
  hzero := hzero
  hexact := hexact
  P := fun n => integralBirthLattice P V p ell e schedule n
  K := K
  hPmono := fun n => integralBirthLattice_mono P V p ell e schedule n
  hKmono := hKmono
  hKfree := hKfree
  hstep := hstep

/-- **THE P-FIELD RECEIPT**: the closed instance's produced-cycle lattices
are the integral birth lattices, verbatim. -/
theorem foldSourceState_P {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {cl : A →ₗ[ℚ] B}
    (P : GSTPersistentDFold.Program GSTPermanentGeometryReserve.Address
      GSTPermanentGeometryReserve.Address A B cl)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (e : GeometricTargetExtension P V p ell)
    (schedule : ℕ → GSTPermanentGeometryReserve.Address)
    (T : Type*) [AddCommGroup T]
    (delta : B →+ T)
    (hzero : ∀ a : A, delta (cl a) = 0)
    (hexact : ∀ b : B, delta b = 0 → ∃ a : A, cl a = b)
    (K : ℕ → Submodule ℤ B)
    (hKmono : ∀ n : ℕ, K n ≤ K (n + 1))
    (hKfree : ∀ n : ℕ, ∀ b ∈ K n, delta b = 0)
    (hstep : ∀ n : ℕ,
      (∃ a : A, a ∈ integralBirthLattice P V p ell e schedule (n + 1)
        ∧ a ∉ integralBirthLattice P V p ell e schedule n)
      ∨ (∃ b : B, b ∈ K (n + 1) ∧ b ∉ K n))
    (n : ℕ) :
    (foldSourceState P V p ell e schedule T delta hzero hexact K hKmono
      hKfree hstep).P n
      = integralBirthLattice P V p ell e schedule n :=
  rfl

/-- **THE OWNER'S OWN RECYCLING LAW RUNS ON THE INSTANCE**: every element
of the charge-free sector is the read of an actual cycle — the kernel-green
`GSTRecursiveDFoldSource.charge_free_sector_reads`, applied to the closed
instance: recycling never leaves the integral lattice. -/
theorem recycled_sector_reads {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] {cl : A →ₗ[ℚ] B}
    (P : GSTPersistentDFold.Program GSTPermanentGeometryReserve.Address
      GSTPermanentGeometryReserve.Address A B cl)
    (V : SmoothProjectiveComplexScheme) (p ell : ℕ)
    (e : GeometricTargetExtension P V p ell)
    (schedule : ℕ → GSTPermanentGeometryReserve.Address)
    (T : Type*) [AddCommGroup T]
    (delta : B →+ T)
    (hzero : ∀ a : A, delta (cl a) = 0)
    (hexact : ∀ b : B, delta b = 0 → ∃ a : A, cl a = b)
    (K : ℕ → Submodule ℤ B)
    (hKmono : ∀ n : ℕ, K n ≤ K (n + 1))
    (hKfree : ∀ n : ℕ, ∀ b ∈ K n, delta b = 0)
    (hstep : ∀ n : ℕ,
      (∃ a : A, a ∈ integralBirthLattice P V p ell e schedule (n + 1)
        ∧ a ∉ integralBirthLattice P V p ell e schedule n)
      ∨ (∃ b : B, b ∈ K (n + 1) ∧ b ∉ K n))
    (n : ℕ) {b : B} (hb : b ∈ K n) :
    ∃ a : A,
      (foldSourceState P V p ell e schedule T delta hzero hexact K hKmono
        hKfree hstep).red a = b :=
  GSTRecursiveDFoldSource.charge_free_sector_reads
    (foldSourceState P V p ell e schedule T delta hzero hexact K hKmono
      hKfree hstep) n hb

/-! ## Receipts -/

#check @integralBirthLattice
#check @integralBirthLattice_mono
#check @birth_mem_integralBirthLattice
#check @run_terminal_integral_graded
#check @integral_lattice_le_mirror
#check @mirror_eq_rational_envelope
#check @ofShadowRead
#check @ofShadowRead_shadow
#check @ofShadowRead_packet
#check @ofShadowRead_integralBirthLattice
#check @extension_shadow_surjective_over_lattice
#check @extension_carry_stays_free_over_lattice
#check @foldSourceState
#check @foldSourceState_P
#check @recycled_sector_reads

/- The extension's own laws consumed (CI-checked citations). -/
#check @GSTGeometricTargetSpaceExtension.birthFiltration
#check @GSTGeometricTargetSpaceExtension.birthFiltration_mono
#check @GSTGeometricTargetSpaceExtension.birth_mem_birthFiltration
#check @GSTGeometricTargetSpaceExtension.wave_mints_from_permanent_packet
#check @GSTGeometricTargetSpaceExtension.toCore
#check @GSTGeometricTargetSpaceExtension.coreChart
#check @GSTGeometricTargetSpaceExtension.GeometricTargetExtension
/- The owner's produced-cycle lattice machine consumed. -/
#check @GSTRecursiveDFoldSource.FoldSourceState
#check @GSTRecursiveDFoldSource.charge_free_sector_reads
/- The landed target-space primitives consumed. -/
#check @GSTGeometricTargetSpace.shadow
#check @GSTGeometricTargetSpace.enrichWithCarry
#check @GSTGeometricTargetSpace.zero_lt_four
#check @GSTGeometricTargetSpace.one_lt_four
/- The owner's fold-stability consumed. -/
#check @GSTPersistentDFold.Program.birth
#check @GSTPersistentDFold.Program.nativeRun
#check @GSTPersistentDFold.Program.State

#print axioms integralBirthLattice_mono
#print axioms birth_mem_integralBirthLattice
#print axioms run_terminal_integral_graded
#print axioms integral_lattice_le_mirror
#print axioms mirror_eq_rational_envelope
#print axioms ofShadowRead_shadow
#print axioms ofShadowRead_integralBirthLattice
#print axioms extension_shadow_surjective_over_lattice
#print axioms extension_carry_stays_free_over_lattice
#print axioms foldSourceState_P
#print axioms recycled_sector_reads

end GSTBirthIntegralExactness

end -- noncomputable section
