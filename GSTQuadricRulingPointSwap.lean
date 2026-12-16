import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricWorld
import GSTQuadricSeeds
import GSTQuadricRulingInvolution
import GSTQuadricRulingAction

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# STRIKE 140 — THE RULING POINT SWAP (the W front's named gap, closed)

THE TARGET: `QuadricRulingPointSwap m` — the single named DRAFT-GAP of the
W front (the Route C draft, `GSTQuadricRulingWordRouteC.lean` §0; the
route report `research/records/FRONT-W-route-report.md` gap 1):

  `(quadricRulingInvolution m).hom (quadricRulingPointA m) =
    quadricRulingPointB m` (and back),

the involution `σ : X_j ↦ X_{2m+1-j}` exchanges the two ruling generic
points.  Discharged — UNCONDITIONALLY, at every `m` (no `NeZero` hypothesis:
the battle is pure index arithmetic).

THE ROUTE (the finite-line twin, GATE-L's own point-action machinery,
`GSTFiniteLineCycleCorrespondenceAction.lean:150-256`, all green —
transposed):

* **L1 — the point-action receipt** (`quadricRulingInvolution_apply_ideal`):
  applying the ruling involution to a point takes the point's homogeneous
  ideal to its comap under the graded swap — the pin's
  `ProjectiveSpectrum.comapFun` coercion chain, closed by the show-bridge
  `rfl` (the twin's `finiteLineCycle_apply_ideal`, :164-168).
* **L2 — the ideal exchange** (`quadricRulingIdealA_comap_swap`): the comap
  of the A-side ruling homogeneous ideal (span of the TAIL variable images
  `q(X_j)`, `j > m`) under the graded swap IS the B-side ruling homogeneous
  ideal (span of the HEAD variable images): the swap's variable action
  `X_a ↦ X_{2m+1-a}` turns the order flip `j ≤ m ↔ 2m+1-j > m` into the
  span re-indexing (the twin's `lineRotate_comap_genericIdeal`, :189-205 —
  the block arithmetic replaced by the plain order flip, `omega` after
  `quadSwapEquiv_val`).
* **L3 — the point exchange** (`quadricRulingInvolution_pointA/_pointB`):
  the ideal equality implies the point equality through the
  CARRIER-GENERIC `projectiveSpectrum_ext`
  (`GSTFiniteLinePointAlgebra.lean:788-797` — stated for an arbitrary graded
  ring, so the quadric twin is the same theorem), and L1 ∘ L2 closes it;
  the back half rides the point-level square law
  `quadricRulingInvolution_apply_apply` (`GSTQuadricRulingAction.lean:95-99`).

Honesty ledger: every statement is proved UNCONDITIONALLY.  No `sorry`, no
new axioms, no `native_decide`.  The GitHub CI lane
`gst-quadric-ruling-point-swap.yml` owns the kernel check (repo law).
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld
open GSTQuadricSeeds GSTQuadricRulingInvolution GSTQuadricRulingAction
open MvPolynomial

namespace GSTQuadricRulingPointSwap

/-! ## §1 The swap's variable action and the two span receipts -/

/-- **THE SWAP'S VARIABLE ACTION** — the graded swap carries the image of
`X a` to the image of `X (2m+1-a)` (the descent square
`quadQuotientSwapLift_mk` + the rename rule `quadRingSwapHom_X`; the
show-bridge into the Lift is the involution file's own `map_mem`
pattern, `GSTQuadricRulingInvolution.lean:308-314`). -/
theorem quadSwapGraded_X (m : ℕ) (a : Fin (2 * m + 2)) :
    quadSwapGraded m (quadQuotientMap m (X a)) =
      quadQuotientMap m (X (quadSwapEquiv m a)) := by
  show quadQuotientSwapLift m (quadQuotientMap m (X a)) = _
  rw [quadQuotientSwapLift_mk, quadRingSwapHom_X]

/-- **THE FIRST SPAN RECEIPT** — every B-side generator (a HEAD variable
image, `j ≤ m`) comaps into the A-side ideal: the swap carries `q(X_j)` to
`q(X_{2m+1-j})` with `2m+1-j > m` (the twin's
`lineGenericIdeal_le_comap_rotate` at the quadric's plain order flip:
`Ideal.span_le` + the comap membership + `quadSwapGraded_X`, the index
arithmetic by `quadSwapEquiv_val` + `omega`).

THE COE LAW (run 47258172644, repair 1): the `mem_comap` rewrite's output
rides the RINGHOM coe `⇑(σ.toRingHom)`, while `quadSwapGraded_X`'s pattern
rides the GRADED coe `⇑σ` — `rw`'s keyed matching does NOT unfold the one
into the other (defeq yes, syntax no).  The repair: the Iff's `.mpr` in
`refine` (defeq-unification, no pattern matching), then the `show`-bridge
into the graded-coe spelling, then the same-spelling `rw`. -/
theorem quadSideIdealB_le_comap (m : ℕ) :
    quadSideIdeal m (quadSideB m) ≤
      (quadSideIdeal m (quadSideA m)).comap (quadSwapGraded m).toRingHom := by
  rw [quadSideIdeal, quadSideIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  show quadQuotientMap m (X (j : Fin (2 * m + 2))) ∈
    (quadSideIdeal m (quadSideA m)).comap (quadSwapGraded m).toRingHom
  refine (Ideal.mem_comap).mpr ?_
  show quadSwapGraded m (quadQuotientMap m (X (j : Fin (2 * m + 2)))) ∈
    quadSideIdeal m (quadSideA m)
  rw [quadSwapGraded_X]
  refine mem_quadricRulingIdealA m ?_
  have h1 := quadSwapEquiv_val m (j : Fin (2 * m + 2))
  have h2 := j.2
  change ¬ (m < ((j : Fin (2 * m + 2)) : ℕ)) at h2
  omega

/-- **THE SECOND SPAN RECEIPT** — every A-side generator (a TAIL variable
image, `j > m`) comaps into the B-side ideal: the swap carries `q(X_j)` to
`q(X_{2m+1-j})` with `2m+1-j ≤ m` (the coe law of repair 1 applies). -/
theorem quadSideIdealA_le_comap (m : ℕ) :
    quadSideIdeal m (quadSideA m) ≤
      (quadSideIdeal m (quadSideB m)).comap (quadSwapGraded m).toRingHom := by
  rw [quadSideIdeal, quadSideIdeal, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  show quadQuotientMap m (X (j : Fin (2 * m + 2))) ∈
    (quadSideIdeal m (quadSideB m)).comap (quadSwapGraded m).toRingHom
  refine (Ideal.mem_comap).mpr ?_
  show quadSwapGraded m (quadQuotientMap m (X (j : Fin (2 * m + 2)))) ∈
    quadSideIdeal m (quadSideB m)
  rw [quadSwapGraded_X]
  refine mem_quadricRulingIdealB m ?_
  have h1 := quadSwapEquiv_val m (j : Fin (2 * m + 2))
  have h2 := j.2
  change ¬ (((j : Fin (2 * m + 2)) : ℕ) < m + 1) at h2
  omega

/-! ## §2 L2 — the ideal exchange -/

/-- **L2 — THE IDEAL EXCHANGE.**  The comap of the A-side ruling
homogeneous ideal under the graded swap IS the B-side ruling homogeneous
ideal.  Both inclusions: ≥ is the first span receipt of §1 verbatim; ≤ is
elementwise — a member `y` (with `σ y` in the A-side ideal) is `σ (σ y)`
by the graded roundtrip `quadSwapGraded_sq`, and the second span receipt
maps `σ y`'s A-membership into the B-side ideal (the twin's
`lineRotate_commap_genericIdeal` shape, `:189-205`). -/
theorem quadricRulingIdealA_comap_swap (m : ℕ) :
    (quadSideHomogeneousIdeal m (quadSideA m)).comap (quadSwapGraded m) =
      quadSideHomogeneousIdeal m (quadSideB m) := by
  refine HomogeneousIdeal.ext ?_
  rw [HomogeneousIdeal.toIdeal_comap, quadSideHomogeneousIdeal_toIdeal,
    quadSideHomogeneousIdeal_toIdeal]
  apply le_antisymm
  · intro y hy
    rw [Ideal.mem_comap] at hy
    have hround : quadSwapGraded m (quadSwapGraded m y) = y := by
      rw [← GradedRingHom.comp_apply, quadSwapGraded_sq, GradedRingHom.id_apply]
    rw [← hround]
    exact Ideal.mem_comap.mp (quadSideIdealA_le_comap m hy)
  · exact quadSideIdealB_le_comap m

/-! ## §3 L1 + L3 — the point-action receipt and the point exchange -/

/-- **L1 — THE INVOLUTION'S POINT ACTION AT THE IDEAL LEVEL.**  Applying
the ruling involution to a point takes the point's homogeneous ideal to
its comap under the graded swap (the pin chain
`ProjectiveSpectrum.comapFun`, closed by the show-bridge `rfl` — the
twin's `finiteLineCycle_apply_ideal`,
`GSTFiniteLineCycleCorrespondenceAction.lean:164-168`; `quadricRulingInvolution`'s
`hom` field IS the `Proj.map`, the projection of the constructor). -/
theorem quadricRulingInvolution_apply_ideal (m : ℕ) (x : quadricScheme m) :
    ((quadricRulingInvolution m).hom x).asHomogeneousIdeal =
      x.asHomogeneousIdeal.comap (quadSwapGraded m) :=
  show ((Proj.map (quadSwapGraded m) (quadSwap_irrelevant_le m)) x).asHomogeneousIdeal
      = x.asHomogeneousIdeal.comap (quadSwapGraded m) from rfl

/-- **L3 — THE INVOLUTION CARRIES THE A-POINT TO THE B-POINT.**  The
ideal equality (L1 at the A-point, composed with L2) implies the point
equality through the carrier-generic `projectiveSpectrum_ext`
(`GSTFiniteLinePointAlgebra.lean:788-797`, stated for an arbitrary graded
ring); the composition is term-mode `Eq.trans` (the twin's
`finiteLineCycle_genericPoint`, `:240-245` — the middle types close by
the definitional `quadSidePoint` field). -/
theorem quadricRulingInvolution_pointA (m : ℕ) :
    (quadricRulingInvolution m).hom (quadricRulingPointA m) =
      quadricRulingPointB m := by
  have h1 := quadricRulingInvolution_apply_ideal m (quadricRulingPointA m)
  have h2 := quadricRulingIdealA_comap_swap m
  refine GSTFiniteLinePointAlgebra.projectiveSpectrum_ext ?_
  exact h1.trans h2

/-- **L3's BACK HALF** — the involution carries the B-point back to the
A-point: the A-half composed with the point-level square law
(`quadricRulingInvolution_apply_apply`,
`GSTQuadricRulingAction.lean:95-99`). -/
theorem quadricRulingInvolution_pointB (m : ℕ) :
    (quadricRulingInvolution m).hom (quadricRulingPointB m) =
      quadricRulingPointA m := by
  have hA := quadricRulingInvolution_pointA m
  rw [← hA]
  exact quadricRulingInvolution_apply_apply m (quadricRulingPointA m)

/-! ## §4 The gate and its discharge -/

/-- **THE RULING POINT SWAP GATE** (the Route C draft's named point-level
gate, `GSTQuadricRulingWordRouteC.lean` §0) — the involution exchanges the
two ruling generic points. -/
def QuadricRulingPointSwap (m : ℕ) : Prop :=
  (quadricRulingInvolution m).hom (quadricRulingPointA m) =
      quadricRulingPointB m ∧
    (quadricRulingInvolution m).hom (quadricRulingPointB m) =
      quadricRulingPointA m

/-- **THE RULING POINT SWAP — DISCHARGED.**  The W front's single named
DRAFT-GAP (the FRONT-W route report's gap 1) is closed: the involution
exchanges the two ruling generic points, unconditionally, at every `m`.
With `quadricRulingSeedSwap_of_pointSwap` (the Route C draft's §0
reduction, green given this gate), `QuadricRulingSeedSwap` — the
redesigned middle cycle class's one named input — follows at every
lattice `m ≥ 1`. -/
theorem quadricRulingPointSwap (m : ℕ) : QuadricRulingPointSwap m :=
  ⟨quadricRulingInvolution_pointA m, quadricRulingInvolution_pointB m⟩

/-! ## Receipts -/

#check quadSwapGraded_X
#check quadSideIdealB_le_comap
#check quadSideIdealA_le_comap
#check quadricRulingIdealA_comap_swap
#check quadricRulingInvolution_apply_ideal
#check quadricRulingInvolution_pointA
#check quadricRulingInvolution_pointB
#check QuadricRulingPointSwap
#check quadricRulingPointSwap

#print axioms quadSwapGraded_X
#print axioms quadSideIdealB_le_comap
#print axioms quadSideIdealA_le_comap
#print axioms quadricRulingIdealA_comap_swap
#print axioms quadricRulingInvolution_apply_ideal
#print axioms quadricRulingInvolution_pointA
#print axioms quadricRulingInvolution_pointB
#print axioms quadricRulingPointSwap

end GSTQuadricRulingPointSwap

end -- noncomputable section
