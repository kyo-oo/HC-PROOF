import Mathlib
import GSTToleranceTransferL1
import GSTNativeWorldtraceSourceReturn
import GSTHodgeNativeWorldtraceOrbit

/-!
# GST TRANSFERRED MOD-3 UNITS (WAVE 7, LANE 7-e) — LAW 11: THE 3-ADIC
TWIN OF THE TOLERANCE TRANSFER

The shadow-block mod-3 unit digits of the middle-orbit span transfer to
center unit-digit witnesses. NO middle cyclicity: the kernel block of
`L := middleRecoverBetti E S` stays untouched and free (a Krylov-cyclic
middle certificate would spend orbit vectors on kernel directions the
center never sees), while the shadow block of the orbit frame is the
identity — `det ≡ 1 (mod 3)` — so ternary unit-digit addresses survive
the recovery into the center basis unchanged.

Glue over the CI-green pieces, cited in situ:

* `GSTToleranceTransferL1.transferred_span_mem_of_middle_span_mem`
  (the span-image lemma) sends a middle-orbit-span packet `y` to
  `L y ∈ span ℚ (range (transferredHodgeOrbit E S C))`, and
  `GSTToleranceTransferL1.transferred_orbit_span_le_center_fiber`
  lands it in the genuine rational `(p,p)` fiber of the center.
* `GSTToleranceTransferL1.transferred_tolerance_packet` attaches that
  image inside the fiber-attached transferred-orbit span `U`.
* `GSTNativeWorldtraceSourceReturn.actual_source_of_unit_digit_sources`,
  applied to `U.subtype` (the `GSTHodgeNativeWorldtraceOrbit.lean`
  maneuver at lines 123–140), closes the fiber: each basis vector `b j`
  equals a `U`-element up to a `(3:ℚ)`-multiple of an integral decode
  vector, which is exactly the lemma's unit-digit hypothesis shape.
* Each `U`-generator IS the class of an ACTUAL native center cycle
  (`transferredHodgeOrbit_cycleClass`: no cyclicity hypothesis), so the
  forced-full span is algebraic; the closing stretch mirrors
  `GSTToleranceTransferL1.payload_of_center_l1_tolerance` verbatim.

Honesty ledger: the statement below is exactly what the proof delivers;
no new geometry is introduced — only glue over the CI-green pieces
cited in situ.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeAtomicSpan
open GSTClassicalHodgeRankFreeArsenalIrreducibility
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTUniversalChowRetractToTarget
open GSTCrossWorldCertificateTransfer
open GSTNativeWorldtraceSourceReturn

namespace GSTTransferredMod3Units

variable {X Y M : SmoothProjectiveComplexScheme}
variable {HX : HodgeBigradedBettiData X}
variable {HY : HodgeBigradedBettiData Y}
variable {HM : HodgeBigradedBettiData M}
variable {p r : ℕ}

/-- **LAW 11 — TRANSFERRED MOD-3 UNIT PAYLOAD.** Assume only: for every
center-fiber basis vector `b j` there is a packet `y` in the middle
certificate's orbit span whose recovered image addresses `b j` up to a
`(3:ℚ)`-multiple of an integral decode vector (the shadows addressed in
the center basis; shadow block identity, `det ≡ 1 (mod 3)`). Then every
rational `(p,p)` Hodge class of X is the class of an ACTUAL native
codimension-p cycle on X. The kernel block is free: no middle
cyclicity is assumed. -/
theorem hodgePayload_of_transferred_mod3_units
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (hE : CenterRecoverPreservesHodge E)
    (hS : BettiRecoverPreservesHodge S)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r))
    {d : ℕ} (b : Module.Basis (Fin (d+1)) ℚ (ClassicalHodgeFiber X HX p))
    (hunit : ∀ j : Fin (d+1), ∃ y ∈ Submodule.span ℚ
        (Set.range fun n : ℕ => (C.hodgeOrbit n).1),
        ∃ e : Fin (d+1) → ℤ,   -- shadows addressed in the center basis:
        middleRecoverBetti E S y = (b j).1 + (3:ℚ) • (decode b e).1) :
    ∀ alpha ∈ rationalHodgeSubspace (HX.hodgeBigrading p),
      ∃ Z : codimensionCycles X.X p, HX.cycleClass p Z = alpha := by
  intro alpha halpha
  -- The fiber-attached transferred-orbit span (the 3-adic source).
  let U : Submodule ℚ (ClassicalHodgeFiber X HX p) :=
    Submodule.span ℚ (Set.range fun n : ℕ =>
      (⟨transferredHodgeOrbit E S C n,
         transferredHodgeOrbit_hodge E S hE hS C n⟩ :
        ClassicalHodgeFiber X HX p))
  -- Each generator of U is the class of an ACTUAL native center cycle
  -- (`transferredHodgeOrbit_cycleClass`: no cyclicity needed).
  have hle : U ≤ AlgebraicHodgeSubspace X HX p := by
    apply Submodule.span_le.mpr
    rintro v ⟨n, rfl⟩
    show (⟨transferredHodgeOrbit E S C n,
        transferredHodgeOrbit_hodge E S hE hS C n⟩ :
      ClassicalHodgeFiber X HX p) ∈ AlgebraicHodgeSubspace X HX p
    rw [mem_AlgebraicHodgeSubspace_iff]
    rw [← smoothProjective_cycleClass_range_eq_atomic_span X HX p]
    exact ⟨nativeCenterFromRationalMiddleCycle E S (C.nativeOrbit n),
      (transferredHodgeOrbit_cycleClass E S C n).symm⟩
  -- Unit-digit addresses close the fiber: the corpus U.subtype maneuver.
  have hsurj : Function.Surjective U.subtype := by
    apply actual_source_of_unit_digit_sources U.subtype b
    intro j
    obtain ⟨y, hy, e, haddr⟩ := hunit j
    -- L y lands in the genuine rational (p,p) fiber of the center ...
    have hLy : middleRecoverBetti E S y ∈
        rationalHodgeSubspace (HX.hodgeBigrading p) :=
      GSTToleranceTransferL1.transferred_orbit_span_le_center_fiber E S hE hS C
        (GSTToleranceTransferL1.transferred_span_mem_of_middle_span_mem
          E S C y hy)
    -- ... and its fiber attachment lies inside U.
    have hUmem : (⟨middleRecoverBetti E S y, hLy⟩ :
        ClassicalHodgeFiber X HX p) ∈ U :=
      GSTToleranceTransferL1.transferred_tolerance_packet E S hE hS C y hy
    refine ⟨⟨⟨middleRecoverBetti E S y, hLy⟩, hUmem⟩, e, ?_⟩
    change (⟨middleRecoverBetti E S y, hLy⟩ :
      ClassicalHodgeFiber X HX p) = b j + (3:ℚ) • decode b e
    exact Subtype.ext haddr
  -- Hence U is the whole center fiber.
  have hUtop : U = ⊤ := by
    apply top_unique
    intro x hx
    obtain ⟨u, hu⟩ := hsurj x
    change (u : ClassicalHodgeFiber X HX p) = x at hu
    exact hu ▸ u.property
  -- The whole fiber is algebraic; assemble the payload.
  rw [hUtop] at hle
  have haltop : AlgebraicHodgeSubspace X HX p = ⊤ := top_unique hle
  have ha : (⟨alpha, halpha⟩ : ClassicalHodgeFiber X HX p) ∈
      AlgebraicHodgeSubspace X HX p := by
    rw [haltop]
    trivial
  rw [mem_AlgebraicHodgeSubspace_iff] at ha
  rw [← smoothProjective_cycleClass_range_eq_atomic_span X HX p] at ha
  exact ha

end GSTTransferredMod3Units
end
