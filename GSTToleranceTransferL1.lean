import GSTHilbertToleranceL1
import GSTCrossWorldCertificateTransfer

/-!
# GST TOLERANCE TRANSFER L1 (WAVE 7, LANE 7-a) — LAW 7: THE KERNEL-FREE
ℓ¹ TOLERANCE TRANSFER (F1′)

Composing the wave-6 ℓ¹-widened finite Hilbert tolerance
(`GSTHilbertToleranceL1.finiteHilbertTolerance_l1`) with the cross-world
certificate transfer of `GSTCrossWorldCertificateTransfer` — WITHOUT any
middle cyclicity.

## Why cyclicity is not needed

Write `L := middleRecoverBetti E S` (the complete Betti recovery from the
stabilized middle world M down to the original center X). The middle
fiber is strictly bigger than the center fiber: `L` has a kernel (the
blowup and projective-stabilization directions), and a Krylov-cyclic
middle certificate spends orbit vectors on kernel directions that the
center never sees. The ℓ¹ tolerance is pointwise — it only demands
packets near chosen targets — so packets restricted to the shadow
(center-relevant) directions suffice:

* (a) `payload_of_center_l1_tolerance`: if the fiber-attached
  transferred orbit supplies an ℓ¹-packet (distance < 1 in the `b`-basis
  coordinates) near each basis vector of the center fiber, then every
  rational `(p,p)` Hodge class of X is the class of an actual native
  codimension-p cycle on X. Each transferred orbit vector IS the class
  of an actual native center cycle (`transferredHodgeOrbit_cycleClass`,
  no cyclicity hypothesis), so the whole tolerance-forced fiber span is
  algebraic.
* (b) `transferred_tolerance_packet`: the middle-side bridge. Packets in
  the middle orbit span transfer: `L` is linear, so the image of the
  middle orbit span is the ambient transferred span (span-image lemma
  over `middleRecoverBetti`), and the fiber attachment restates ambient
  span membership along the fiber subtype. The Hodge membership of the
  attached vector follows summand-wise from `transferredHodgeOrbit_hodge`
  plus `Submodule` closure, since `L ((C.hodgeOrbit n).1)` is
  definitionally `transferredHodgeOrbit E S C n`.
* (c) `hodgePayload_of_transferred_l1_tolerance`: F1′ proper — the
  composed kernel-free gate. The hypothesis carries the fiber attachment
  explicitly and is strictly weaker than `C.IsKrylovCyclic`.
* (d) `transferred_tolerance_of_middle_cyclic`: F1 is the gap-zero
  special case. A Krylov-cyclic middle certificate puts every shadow
  packet `centerStabilizeBetti E S (b j)` into the middle orbit span,
  and `middleRecover_centerStabilize` closes each transported gap to
  exactly `L (u - u) = 0 < 1`.

Honesty ledger: every statement below is exactly what its proof
delivers; no new geometry is introduced — only glue over the CI-green
active-cone pieces cited in situ.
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

namespace GSTToleranceTransferL1

variable {X Y M : SmoothProjectiveComplexScheme}
variable {HX : HodgeBigradedBettiData X}
variable {HY : HodgeBigradedBettiData Y}
variable {HM : HodgeBigradedBettiData M}
variable {p r : ℕ}

/-! ## (a) The center-side tolerance law: pure glue -/

/-- **CENTER-SIDE ℓ¹ TOLERANCE PAYLOAD.** One ℓ¹-packet (distance < 1 in
the `b`-coordinates) from the fiber-attached transferred orbit near each
basis vector of the center fiber already gives every rational `(p,p)`
Hodge class of the arbitrary smooth projective center X an actual native
codimension-p cycle representative. The transferred orbit vectors are the
classes of actual native center cycles with no cyclicity hypothesis, so
the fiber span the tolerance forces to `⊤` is pointwise algebraic. -/
theorem payload_of_center_l1_tolerance
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (hE : CenterRecoverPreservesHodge E)
    (hS : BettiRecoverPreservesHodge S)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r))
    {d : ℕ} (b : Module.Basis (Fin (d+1)) ℚ (ClassicalHodgeFiber X HX p))
    (h : ∀ j : Fin (d+1), ∃ v ∈ Submodule.span ℚ (Set.range fun n : ℕ =>
        (⟨transferredHodgeOrbit E S C n,
           transferredHodgeOrbit_hodge E S hE hS C n⟩ :
          ClassicalHodgeFiber X HX p)),
        ∑ i, |b.repr (b j - v) i| < 1) :
    ∀ alpha : RationalSingularCohomology HX.analytification (2*p),
      alpha ∈ rationalHodgeSubspace (HX.hodgeBigrading p) →
        ∃ Z : codimensionCycles X.X p, HX.cycleClass p Z = alpha := by
  intro alpha halpha
  -- The ℓ¹ tolerance fires on the fiber-attached transferred-orbit span.
  have htop : Submodule.span ℚ (Set.range fun n : ℕ =>
      (⟨transferredHodgeOrbit E S C n,
         transferredHodgeOrbit_hodge E S hE hS C n⟩ :
        ClassicalHodgeFiber X HX p)) = ⊤ :=
    GSTHilbertToleranceL1.finiteHilbertTolerance_l1 d b
      (Submodule.span ℚ (Set.range fun n : ℕ =>
        (⟨transferredHodgeOrbit E S C n,
           transferredHodgeOrbit_hodge E S hE hS C n⟩ :
          ClassicalHodgeFiber X HX p))) h
  -- Every generator of that span is the class of an ACTUAL native center
  -- cycle (`transferredHodgeOrbit_cycleClass`: no cyclicity needed), so
  -- the whole span is algebraic.
  have hle : Submodule.span ℚ (Set.range fun n : ℕ =>
      (⟨transferredHodgeOrbit E S C n,
         transferredHodgeOrbit_hodge E S hE hS C n⟩ :
        ClassicalHodgeFiber X HX p)) ≤
      AlgebraicHodgeSubspace X HX p := by
    apply Submodule.span_le.mpr
    rintro v ⟨n, rfl⟩
    show (⟨transferredHodgeOrbit E S C n,
        transferredHodgeOrbit_hodge E S hE hS C n⟩ :
      ClassicalHodgeFiber X HX p) ∈ AlgebraicHodgeSubspace X HX p
    rw [mem_AlgebraicHodgeSubspace_iff,
      ← smoothProjective_cycleClass_range_eq_atomic_span X HX p]
    exact ⟨nativeCenterFromRationalMiddleCycle E S (C.nativeOrbit n),
      (transferredHodgeOrbit_cycleClass E S C n).symm⟩
  rw [htop] at hle
  have haltop : AlgebraicHodgeSubspace X HX p = ⊤ := top_unique hle
  have ha : (⟨alpha, halpha⟩ : ClassicalHodgeFiber X HX p) ∈
      AlgebraicHodgeSubspace X HX p := by
    rw [haltop]
    trivial
  rw [mem_AlgebraicHodgeSubspace_iff,
    ← smoothProjective_cycleClass_range_eq_atomic_span X HX p] at ha
  exact ha

/-! ## The two green span pieces consumed by the middle-side bridge (b) -/

/-- The ambient transferred-orbit span lies inside the genuine rational
`(p,p)` fiber of the original center X — summand-wise, by
`transferredHodgeOrbit_hodge`. -/
theorem transferred_orbit_span_le_center_fiber
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (hE : CenterRecoverPreservesHodge E)
    (hS : BettiRecoverPreservesHodge S)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r)) :
    Submodule.span ℚ (Set.range (transferredHodgeOrbit E S C)) ≤
      rationalHodgeSubspace (HX.hodgeBigrading p) := by
  apply Submodule.span_le.mpr
  rintro w ⟨n, rfl⟩
  exact transferredHodgeOrbit_hodge E S hE hS C n

/-- **SPAN-IMAGE LEMMA.** The complete recovery `L := middleRecoverBetti`
is ℚ-linear, so the image of the middle certificate's orbit span is
exactly the ambient transferred-orbit span: every middle-span packet `y`
has `L y` a rational combination of transferred orbit vectors. -/
theorem transferred_span_mem_of_middle_span_mem
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r))
    (y : RationalSingularCohomology HM.analytification (2*(p+1+r)))
    (hy : y ∈ Submodule.span ℚ
        (Set.range fun n : ℕ => (C.hodgeOrbit n).1)) :
    middleRecoverBetti E S y ∈
      Submodule.span ℚ (Set.range (transferredHodgeOrbit E S C)) := by
  have hrange : (middleRecoverBetti E S) ''
      (Set.range fun n : ℕ => (C.hodgeOrbit n).1) =
      Set.range (transferredHodgeOrbit E S C) := by
    ext w
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨(C.hodgeOrbit n).1, ⟨n, rfl⟩, rfl⟩
  have himg : Submodule.map (middleRecoverBetti E S)
      (Submodule.span ℚ (Set.range fun n : ℕ => (C.hodgeOrbit n).1)) =
      Submodule.span ℚ (Set.range (transferredHodgeOrbit E S C)) := by
    rw [Submodule.map_span, hrange]
  rw [← himg]
  exact Submodule.mem_map.mpr ⟨y, hy, rfl⟩

/-! ## (b) The middle-side bridge: packets in the middle orbit span -/

/-- **TOLERANCE-PACKET TRANSFER.** A middle-world packet `y` from the
certificate's orbit span transfers into the FIBER-ATTACHED transferred
span on the center: the recovery image of the middle orbit span is the
ambient transferred span (span-image lemma), and ambient span membership
restates along the fiber subtype. The Hodge membership of the attached
vector is derived, summand-wise, from `transferredHodgeOrbit_hodge` plus
`Submodule` closure, since `L ((C.hodgeOrbit n).1)` is definitionally
`transferredHodgeOrbit E S C n`. -/
theorem transferred_tolerance_packet
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (hE : CenterRecoverPreservesHodge E)
    (hS : BettiRecoverPreservesHodge S)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r))
    (y : RationalSingularCohomology HM.analytification (2*(p+1+r)))
    (hy : y ∈ Submodule.span ℚ
        (Set.range fun n : ℕ => (C.hodgeOrbit n).1)) :
    (⟨middleRecoverBetti E S y,
        transferred_orbit_span_le_center_fiber E S hE hS C
          (transferred_span_mem_of_middle_span_mem E S C y hy)⟩ :
        ClassicalHodgeFiber X HX p) ∈
      Submodule.span ℚ (Set.range fun n : ℕ =>
        (⟨transferredHodgeOrbit E S C n,
           transferredHodgeOrbit_hodge E S hE hS C n⟩ :
          ClassicalHodgeFiber X HX p)) := by
  -- The fiber-attached transferred orbit, pushed forward along the
  -- fiber subtype, is the ambient transferred orbit (set level).
  have himg2 : ((rationalHodgeSubspace (HX.hodgeBigrading p)).subtype) ''
      (Set.range fun n : ℕ =>
        (⟨transferredHodgeOrbit E S C n,
           transferredHodgeOrbit_hodge E S hE hS C n⟩ :
          ClassicalHodgeFiber X HX p)) =
      Set.range (transferredHodgeOrbit E S C) := by
    ext w
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨(⟨transferredHodgeOrbit E S C n,
          transferredHodgeOrbit_hodge E S hE hS C n⟩ :
          ClassicalHodgeFiber X HX p), ⟨n, rfl⟩, rfl⟩
  -- Hence the fiber span pushes forward onto the ambient transferred
  -- span (submodule level).
  have hmap : Submodule.map
      (rationalHodgeSubspace (HX.hodgeBigrading p)).subtype
      (Submodule.span ℚ (Set.range fun n : ℕ =>
        (⟨transferredHodgeOrbit E S C n,
           transferredHodgeOrbit_hodge E S hE hS C n⟩ :
          ClassicalHodgeFiber X HX p))) =
      Submodule.span ℚ (Set.range (transferredHodgeOrbit E S C)) := by
    rw [Submodule.map_span, himg2]
  -- Span-image: `L y` lies in the pushed-forward fiber span.
  have hLspan : middleRecoverBetti E S y ∈
      Submodule.map (rationalHodgeSubspace (HX.hodgeBigrading p)).subtype
        (Submodule.span ℚ (Set.range fun n : ℕ =>
          (⟨transferredHodgeOrbit E S C n,
             transferredHodgeOrbit_hodge E S hE hS C n⟩ :
            ClassicalHodgeFiber X HX p))) := by
    rw [hmap]
    exact transferred_span_mem_of_middle_span_mem E S C y hy
  obtain ⟨u, hu, hval⟩ := Submodule.mem_map.mp hLspan
  -- The attached vector is exactly the fiber element the ambient packet
  -- came from (the val equality is the recovered membership equation).
  have hfin : (⟨middleRecoverBetti E S y,
      transferred_orbit_span_le_center_fiber E S hE hS C
        (transferred_span_mem_of_middle_span_mem E S C y hy)⟩ :
      ClassicalHodgeFiber X HX p) = u := Subtype.ext hval.symm
  rw [hfin]
  exact hu

/-! ## (c) F1′: the composed kernel-free gate -/

/-- **F1′ — KERNEL-FREE ℓ¹ TOLERANCE TRANSFER.** Assume only: for every
center-fiber basis vector `b j` there is a packet `y` in the middle
certificate's orbit span whose transported gap is ℓ¹-small,
`∑ i, |b.repr (b j - L y) i| < 1` (the fiber attachment of `L y` is
carried explicitly). Then every rational `(p,p)` Hodge class of X is the
class of an actual native codimension-p cycle on X. The hypothesis is
strictly weaker than `C.IsKrylovCyclic`: middle cyclicity also spans the
kernel of `L`, which the center never sees. -/
theorem hodgePayload_of_transferred_l1_tolerance
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (hE : CenterRecoverPreservesHodge E)
    (hS : BettiRecoverPreservesHodge S)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r))
    {d : ℕ} (b : Module.Basis (Fin (d+1)) ℚ (ClassicalHodgeFiber X HX p))
    (htol : ∀ j : Fin (d+1), ∃ y ∈ Submodule.span ℚ
        (Set.range fun n : ℕ => (C.hodgeOrbit n).1),
        ∃ hy : middleRecoverBetti E S y ∈
          rationalHodgeSubspace (HX.hodgeBigrading p),
        ∑ i, |b.repr (b j - (⟨middleRecoverBetti E S y, hy⟩ :
          ClassicalHodgeFiber X HX p)) i| < 1) :
    ∀ alpha ∈ rationalHodgeSubspace (HX.hodgeBigrading p),
      ∃ Z : codimensionCycles X.X p, HX.cycleClass p Z = alpha := by
  refine payload_of_center_l1_tolerance E S hE hS C b ?_
  intro j
  obtain ⟨y, hymem, hy, hgap⟩ := htol j
  exact ⟨(⟨middleRecoverBetti E S y, hy⟩ : ClassicalHodgeFiber X HX p),
    transferred_tolerance_packet E S hE hS C y hymem, hgap⟩

/-! ## (d) F1 as the gap-zero special case -/

/-- **F1 FROM F1′.** If the middle certificate IS Krylov-cyclic, the
shadows `centerStabilizeBetti E S (b j)` of the center basis vectors lie
in the middle orbit span (cyclicity, ambient form, plus the two record
Hodge laws), and their transported gaps close to exactly
`L (u - u) = 0 < 1` by `middleRecover_centerStabilize`. Hence the cyclic
F1 statement is the gap-zero special case of the kernel-free F1′ gate. -/
theorem transferred_tolerance_of_middle_cyclic
    (E : SchemeExceptionalCenterRetract X Y HX HY p)
    (S : SchemeProjectiveMiddleStabilization Y M HY HM (p+1) r)
    (hE : CenterRecoverPreservesHodge E)
    (hS : BettiRecoverPreservesHodge S)
    (C : RealizedCorrespondenceKrylovCertificate M HM (p+1+r))
    (hCyc : C.IsKrylovCyclic)
    {d : ℕ} (b : Module.Basis (Fin (d+1)) ℚ (ClassicalHodgeFiber X HX p)) :
    ∀ alpha ∈ rationalHodgeSubspace (HX.hodgeBigrading p),
      ∃ Z : codimensionCycles X.X p, HX.cycleClass p Z = alpha := by
  refine hodgePayload_of_transferred_l1_tolerance E S hE hS C b ?_
  intro j
  -- Middle cyclicity, ambient form (the corpus restatement).
  have hcyc' : Submodule.span ℚ (Set.range fun n : ℕ =>
      (⟨(C.hodgeOrbit n).1, (C.hodgeOrbit n).2⟩ :
        rationalHodgeSubspace (HM.hodgeBigrading (p+1+r)))) = ⊤ := hCyc
  have hAmb : Submodule.span ℚ (Set.range fun n : ℕ => (C.hodgeOrbit n).1) =
      rationalHodgeSubspace (HM.hodgeBigrading (p+1+r)) :=
    (Submodule.span_range_subtype_eq_top_iff
      (p := rationalHodgeSubspace (HM.hodgeBigrading (p+1+r)))
      (s := fun n : ℕ => (C.hodgeOrbit n).1)
      (fun n => (C.hodgeOrbit n).2)).mp hcyc'
  -- The shadow of the basis vector lies in the middle fiber (the two
  -- record Hodge laws) ...
  have hmid : centerStabilizeBetti E S (b j).1 ∈
      rationalHodgeSubspace (HM.hodgeBigrading (p+1+r)) := by
    rw [centerStabilizeBetti_apply]
    exact S.preserveHodge (E.exceptionalBetti (b j).1)
      (E.exceptionalPreservesHodge (b j).1 (b j).2)
  -- ... hence in the middle orbit span, by cyclicity.
  have hmem : centerStabilizeBetti E S (b j).1 ∈
      Submodule.span ℚ (Set.range fun n : ℕ => (C.hodgeOrbit n).1) := by
    rw [hAmb]
    exact hmid
  -- The recovered shadow is exactly the basis vector: gap zero.
  have hyy : middleRecoverBetti E S (centerStabilizeBetti E S (b j).1) ∈
      rationalHodgeSubspace (HX.hodgeBigrading p) := by
    rw [middleRecover_centerStabilize]
    exact (b j).2
  refine ⟨centerStabilizeBetti E S (b j).1, hmem, hyy, ?_⟩
  have heq : (⟨middleRecoverBetti E S (centerStabilizeBetti E S (b j).1),
      hyy⟩ : ClassicalHodgeFiber X HX p) = b j :=
    Subtype.ext (middleRecover_centerStabilize E S (b j).1)
  have hzero : b.repr (0 : ClassicalHodgeFiber X HX p) = 0 :=
    LinearEquiv.map_zero b.repr
  rw [heq, sub_self, hzero]
  simp

end GSTToleranceTransferL1
