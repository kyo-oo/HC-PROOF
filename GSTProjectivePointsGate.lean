import Mathlib
import GSTProjectiveOverC
import GSTGeometricRealizationStage2F
import GSTG0GateDischargeGAGA

/-!
# WAVE 8 — THE AMBIENT PROJECTIVE POINTS GATE (G0-A's ℙ^n base case)

The named next strike of the wave-7 round record
(`research/proof-assembly/wave7/`): `ProjectivePointsGateData` — the ONE
named residual of the GAGA strike (`GSTG0GateDischargeGAGA.lean:261`), the
classification of the complex points of EVERY ambient projective space
`ℙ^n_ℂ = Proj (MvPolynomial.homogeneousSubmodule (Fin (n+1)) ℂ)` as the
`ℂ*`-lines of the punctured cone, for all `n` at once:

```
structure ProjectivePointsGateData where
  equiv : ∀ n : Nat, ProjectiveSpacePoint n ≃ projectiveConeSpace n
```

This module CONSTRUCTS the gate: `theProjectivePointsGate` below, and the
G0-A field of the nine-gate ledger becomes a THEOREM with no gate input:

```
theorem g0A_analytification_unconditional (V) : AnalytificationData V
```

## The discipline (the campaign's chart route, lifted from the model worlds)

Every proof transposes a CI-green pattern at the ambient grading with the
quadric quotient and the isotropy equation DELETED (the ambient cone
carries no model equation — `GSTG0GateDischargeGAGA.lean:28-33`):

* **§0** the free chart index `projFree n j := {a : Fin (n+1) // a ≠ j}`,
  the degree-one membership witnesses.
* **§1** the lattice lemmas (the variable span and the irrelevant ideal) at
  the raw polynomial ring (`GSTQuadricPointsGate.lean:90-151`, quotient
  removed; the finite-line twin `GSTFiniteLinePointAlgebra.lean:828-868`).
* **§2** the cover strike — every section's image point has a non-vanishing
  chart variable (`GSTQuadricPointsGate.lean:161-197`).
* **§3** the ambient chart algebra — the ratio assignment `X_a / X_j`
  (`GSTQuadricSmoothness.lean:§6-§7`, quotient removed), the away-fraction
  calculus, the homogeneous evaluation, the chart square.
* **§4** the block evaluation `X_j ↦ 1` (the quadric `quadBlockEval`,
  partner branch deleted), the chart map's surjectivity, the `awayLift`
  retraction (`GSTQuadricSmoothness.lean:1125-1233`).
* **§5** the chart-point classification (`GSTQuadricPointsGate.lean:206-268`).
* **§6** the chart sections — the construction of complex points from
  ratio data and the reading of arbitrary sections through a chart
  (`GSTQuadricChartSections.lean`, verbatim).
* **§7** the membership↔reading bridge (GAP-C at the ambient grading,
  `GSTQuadricPointsGateDischarge.lean:519-722`).
* **§8** the gate assembly — the minimal covering chart (forward), the
  minimal nonzero coordinate (backward), the two laws, THE GATE, and the
  unconditional G0-A landing (`GSTQuadricPointsGateDischarge.lean:§2-§6`).

Zero placeholder tokens anywhere in this module.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000
set_option autoImplicit false

noncomputable section

open CategoryTheory
open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2F
open GSTG0GateDischargeGAGA
open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GSTProjectivePointsGate

/-! ## §0 The free chart index and the grading basics -/

/-- **THE FREE CHART INDEX** — the variables other than the chart's own:
the ambient twin of the quadric `quadFree` (one exclusion only; the ambient
cone carries no partner equation). -/
abbrev projFree (n : ℕ) (j : Fin (n + 1)) : Type :=
  {a : Fin (n + 1) // a ≠ j}

/-- The smul-degree collapse, proved once in isolation (the quadric lane's
`nsmul_one_eq`, `GSTQuadricSmoothness.lean:525-528`). -/
private theorem nsmul_one_eq (n : ℕ) : n • 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih => rw [succ_nsmul, ih]

/-- **THE CHART VARIABLE IS HOMOGENEOUS OF DEGREE ONE** — the degree
witness carried by every `Away` operation at the ambient grading (the
`quadCoverHomogeneousOneQ` twin). -/
theorem projXOne (n : ℕ) (j : Fin (n + 1)) :
    MvPolynomial.X j ∈ ProjectiveGrading n 1 :=
  (MvPolynomial.mem_homogeneousSubmodule 1 (MvPolynomial.X j)).mpr
    (MvPolynomial.isHomogeneous_X ℂ j)

/-- **THE SMUL FORM** — the same membership in the `Away.mk` degree shape
(the `quadX_mem_smul_one` twin, `GSTQuadricSmoothness.lean:538-542`). -/
theorem projXMemSmulOne (n : ℕ) (a : Fin (n + 1)) :
    MvPolynomial.X a ∈ ProjectiveGrading n (1 • 1) := by
  have h : (1 : ℕ) • 1 = 1 := nsmul_one_eq 1
  rw [h]
  exact projXOne n a

/-- **THE SMUL-MEMBERSHIP TRANSPORT** — degree `N` membership transported to
the `Away.mk` degree shape (the `quadQuotientMap_mem_quadGrading_smul`
twin, `GSTQuadricSmoothness.lean:530-534`, quotient removed). -/
theorem projMemSmul {n : ℕ} {N : ℕ} {t : MvPolynomial (Fin (n + 1)) ℂ}
    (ht : t ∈ ProjectiveGrading n N) :
    t ∈ ProjectiveGrading n (N • 1) := by
  have h : N • 1 = N := nsmul_one_eq N
  rw [h]
  exact ht

/-- **THE CONSTANTS THROUGH THE DEGREE-ZERO PIECE, THE RING-MAP FORM** —
the pin's `SetLike.GradeZero.coe_algebraMap` (the exact `quadHzero`
shape, `GSTQuadricSmoothness.lean:469-472`): the degree-zero constant
coerces to the raw ring's algebra-map image (the form the block
evaluation's `commutes` consumes). -/
theorem projHZeroMap (n : ℕ) (c : ℂ) :
    (algebraMap ℂ (ProjectiveGrading n 0) c : MvPolynomial (Fin (n + 1)) ℂ) =
      algebraMap ℂ (MvPolynomial (Fin (n + 1)) ℂ) c :=
  SetLike.GradeZero.coe_algebraMap (ProjectiveGrading n) c

/-- **THE CONSTANTS THROUGH THE DEGREE-ZERO PIECE, THE `C` FORM** — the
fully-evaluated spelling (used by the constant evaluation). -/
theorem projHZero (n : ℕ) (c : ℂ) :
    (algebraMap ℂ (ProjectiveGrading n 0) c : MvPolynomial (Fin (n + 1)) ℂ) =
      MvPolynomial.C c := by
  rw [projHZeroMap n c, MvPolynomial.algebraMap_eq]

/-! ## §1 The lattice lemmas (the variable span and the irrelevant ideal) -/

/-- **THE VARIABLE-SPAN LEMMA** — a positive-degree homogeneous polynomial
lies in the ideal generated by the variables: each support monomial has a
positive exponent, hence factors through the corresponding variable (the
quadric twin `quadHomogeneous_pos_mem_span_X`,
`GSTQuadricPointsGate.lean:90-129`, at the raw polynomial ring). -/
theorem projHomogeneousPosMemSpanX {n : ℕ} {N : ℕ} (hn : 0 < N)
    (t : MvPolynomial (Fin (n + 1)) ℂ) (ht : IsHomogeneous t N) :
    t ∈ Ideal.span (Set.range (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)) := by
  rw [MvPolynomial.as_sum t]
  refine Submodule.sum_mem _ fun e he => ?_
  have hce : MvPolynomial.coeff e t ≠ 0 :=
    (MvPolynomial.mem_support_iff).mp he
  have hwe : Finsupp.weight 1 e = N := ht hce
  obtain ⟨a, ha⟩ : ∃ a : Fin (n + 1), 0 < e a := by
    by_contra hcon
    have hcon' : ∀ j : Fin (n + 1), ¬(0 < e j) := fun j h' => hcon ⟨j, h'⟩
    have he0 : e = 0 := Finsupp.ext fun j => by
      have := hcon' j
      simp only [Finsupp.zero_apply]
      omega
    rw [he0, map_zero] at hwe
    omega
  have hsplit : e = Finsupp.erase a e + Finsupp.single a (e a) := by
    ext j
    by_cases hja : j = a
    · subst hja
      simp [Finsupp.add_apply, Finsupp.erase_same, Finsupp.single_eq_same]
    · simp [Finsupp.add_apply, Finsupp.erase_ne hja, Finsupp.single_eq_of_ne hja]
  have hmul : ∀ c : ℂ,
      MvPolynomial.monomial (Finsupp.erase a e + Finsupp.single a (e a)) c =
        (X a ^ (e a - 1) * MvPolynomial.monomial (Finsupp.erase a e) c) *
          (X a : MvPolynomial (Fin (n + 1)) ℂ) := by
    intro c
    rw [MvPolynomial.monomial_add_single]
    conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ]
    ring
  have hX : (X a : MvPolynomial (Fin (n + 1)) ℂ) ∈
      Ideal.span (Set.range (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)) :=
    Submodule.subset_span (Set.mem_range_self a)
  rw [hsplit, hmul]
  exact Ideal.mul_mem_left _ _ hX

/-- **THE IRRELEVANT-IDEAL LEMMA** — if every variable lies in an ideal, the
irrelevant ideal lies in it (the quadric twin
`quadIrrelevant_le_of_mem_variables`,
`GSTQuadricPointsGate.lean:136-151`; the ambient membership IS the raw
polynomial membership, so no quotient reflection is needed). -/
theorem projIrrelevantLeOfMemVariables (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (h : ∀ a : Fin (n + 1), MvPolynomial.X a ∈ I) :
    (HomogeneousIdeal.irrelevant (ProjectiveGrading n)).toIdeal ≤ I := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro i hi u hu
  have hring : u ∈ Ideal.span
      (Set.range (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)) :=
    projHomogeneousPosMemSpanX hi u ((MvPolynomial.mem_homogeneousSubmodule i u).mp hu)
  have hmaple : Ideal.span
      (Set.range (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)) ≤ I := by
    rw [Ideal.span_le]
    rintro _ ⟨a, b, rfl⟩
    exact h a
  exact hmaple hring

/-! ## §2 The cover strike -/

/-- **THE IMAGE POINT** — the scheme point of projective space underlying a
complex point `p`, read at the base point `x` (the
`quadricComplexPointImage` twin, `GSTQuadricPointsGate.lean:71-74`). -/
noncomputable def projPointImage (n : ℕ) (p : ProjectiveSpacePoint n)
    (x : complexBase) :
    Proj (ProjectiveGrading n) :=
  p.1 x

/-- **THE COVER STRIKE** — every complex point of projective n-space has a
chart variable avoiding its image point's ideal: a Proj point's homogeneous
prime cannot contain the irrelevant ideal, and all variables in the ideal
would force exactly that (the `quadricComplexPoint_cover` twin,
`GSTQuadricPointsGate.lean:161-170`). -/
theorem projComplexPointCover (n : ℕ) (p : ProjectiveSpacePoint n)
    (x : complexBase) :
    ∃ j : Fin (n + 1), MvPolynomial.X j ∉
      (projPointImage n p x).asHomogeneousIdeal.toIdeal := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  apply (projPointImage n p x).not_irrelevant_le
  show (HomogeneousIdeal.irrelevant (ProjectiveGrading n)).toIdeal ≤
    (projPointImage n p x).asHomogeneousIdeal.toIdeal
  exact projIrrelevantLeOfMemVariables n _ (fun a => hcon a)

/-- **THE `D₊`-MEMBERSHIP BRIDGE** — a non-vanishing variable puts the point
inside the basic open (the `quadBasicOpen_of_avoids` twin,
`GSTQuadricPointsGate.lean:177-184`). -/
private theorem projBasicOpenOfAvoids (n : ℕ) (y : Proj (ProjectiveGrading n))
    {j : Fin (n + 1)} (hj : MvPolynomial.X j ∉
      y.asHomogeneousIdeal.toIdeal) :
    y ∈ Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j) := by
  rw [Proj.mem_basicOpen]
  intro hmem
  exact hj (HomogeneousIdeal.mem_iff.mpr hmem)

/-- **THE COVER, THE `D₊`-MEMBERSHIP FORM** — the image point lies in the
chart territory of some of the `n + 1` charts (the
`quadricComplexPoint_cover_basicOpen` twin,
`GSTQuadricPointsGate.lean:191-197`). -/
theorem projComplexPointCoverBasicOpen (n : ℕ) (p : ProjectiveSpacePoint n)
    (x : complexBase) :
    ∃ j : Fin (n + 1), projPointImage n p x ∈
      Proj.basicOpen (ProjectiveGrading n)
        (MvPolynomial.X j) := by
  obtain ⟨j, hj⟩ := projComplexPointCover n p x
  exact ⟨j, projBasicOpenOfAvoids n _ hj⟩

/-! ## §3 The ambient chart algebra -/

/-- **THE CHART RING HOM** — the ℂ-structure of the chart: the constants
through the degree-zero piece and the `fromZeroRingHom` fraction (the
`quadChartRingHom` twin, `GSTQuadricSmoothness.lean:505-510`). -/
noncomputable def projChartRingHom (n : ℕ) (j : Fin (n + 1)) :
    ℂ →+* HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j) :=
  (HomogeneousLocalization.fromZeroRingHom (ProjectiveGrading n)
    (Submonoid.powers (MvPolynomial.X j))).comp
    (algebraMap ℂ (ProjectiveGrading n 0))

/-- **THE CHART ALGEBRA INSTANCE** — the induced ℂ-algebra structure on the
chart ring, registered through `@[instance] def` (the `quadChartAlgebra`
twin, `GSTQuadricSmoothness.lean:516-520`: the `j` binder lives inside the
`MvPolynomial.X j` spine of the type, which instance synthesis unifies
first-order but the declaration lint cannot see). -/
@[instance]
noncomputable def projChartAlgebra (n : ℕ) (j : Fin (n + 1)) :
    Algebra ℂ (HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j)) :=
  (projChartRingHom n j).toAlgebra

/-- **THE CHART SQUARE** — the away-chart of the structure map is the
`Spec` of the chart's ℂ-structure composite (the `quadChart_awayι_comp'`
twin, `GSTQuadricSmoothness.lean:481-496`). -/
theorem projChartSquare (n : ℕ) (j : Fin (n + 1)) :
    Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j) (projXOne n j)
        zero_lt_one ≫
      projectiveSpaceToBase n =
    Spec.map (CommRingCat.ofHom
      ((HomogeneousLocalization.fromZeroRingHom (ProjectiveGrading n)
          (Submonoid.powers (MvPolynomial.X j))).comp
        (algebraMap ℂ (ProjectiveGrading n 0)))) := by
  rw [show projectiveSpaceToBase n =
      (Proj.toSpecZero (ProjectiveGrading n) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (ProjectiveGrading n 0)))) from rfl,
    ← CategoryTheory.Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  exact congrArg Spec.map
    (CommRingCat.ofHom_comp (algebraMap ℂ (ProjectiveGrading n 0))
      (HomogeneousLocalization.fromZeroRingHom (ProjectiveGrading n)
        (Submonoid.powers (MvPolynomial.X j)))).symm

/-- **THE RATIO ASSIGNMENT** — the per-variable ratio `X a / X j`: the
chart's free generators, at every index (the `quadChartAssign` twin,
`GSTQuadricSmoothness.lean:548-554`, quotient removed). -/
noncomputable def projChartAssign (n : ℕ) (j a : Fin (n + 1)) :
    HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j) :=
  HomogeneousLocalization.Away.mk (ProjectiveGrading n)
    (projXOne n j) 1 (MvPolynomial.X a) (projXMemSmulOne n a)

/-- **THE SELF-RATIO** — the chart assignment of the chart's own variable is
`1` (the `quadChartAssign_self` twin, `GSTQuadricPointsGateDischarge.lean:336-356`). -/
theorem projChartAssignSelf (n : ℕ) (j : Fin (n + 1)) :
    projChartAssign n j j = 1 := by
  show HomogeneousLocalization.Away.mk (ProjectiveGrading n)
      (projXOne n j) 1 (MvPolynomial.X j)
      (projXMemSmulOne n j) = 1
  apply HomogeneousLocalization.val_injective
    (𝒜 := ProjectiveGrading n)
    (x := Submonoid.powers (MvPolynomial.X j))
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
  refine Eq.trans ?_ (Localization.mk_self
    (⟨(MvPolynomial.X j) ^ 1,
      (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩ :
      Submonoid.powers (MvPolynomial.X j)))
  exact congrArg (fun a => Localization.mk a
    ⟨(MvPolynomial.X j) ^ 1,
      (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩) (pow_one _).symm

/-- **THE CHART MAP** — the polynomial evaluation at the free ratio
assignment: `X e ↦ X e / X j` for the free index `e` (the `quadChartMap`
twin, `GSTQuadricSmoothness.lean:558-563`). -/
noncomputable def projChartMap (n : ℕ) (j : Fin (n + 1)) :
    MvPolynomial (projFree n j) ℂ →ₐ[ℂ]
      HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j) :=
  MvPolynomial.aeval (fun e : projFree n j =>
    projChartAssign n j (e : Fin (n + 1)))

/-- **THE CONSTANTS BRIDGE** — the chart map reads the constants exactly as
the chart's ℂ-structure (the `quadChartMap_C_eq` twin,
`GSTQuadricPointsGate.lean:215-220`). -/
theorem projChartMapC (n : ℕ) (j : Fin (n + 1)) (c : ℂ) :
    projChartMap n j (MvPolynomial.C c) = projChartRingHom n j c := by
  show MvPolynomial.aeval (fun e : projFree n j =>
    projChartAssign n j (e : Fin (n + 1))) (MvPolynomial.C c) = _
  rw [MvPolynomial.aeval_C]
  rfl

/-- **THE VARIABLE BRIDGE** — the chart map reads the free variable as the
chart assignment of the free index (the `quadChartMap_X` twin,
`GSTQuadricPointsGateDischarge.lean:299-303`). -/
theorem projChartMapX (n : ℕ) (j : Fin (n + 1)) (e : projFree n j) :
    projChartMap n j (MvPolynomial.X e) =
      projChartAssign n j (e : Fin (n + 1)) := by
  show MvPolynomial.aeval (fun e' : projFree n j =>
    projChartAssign n j (e' : Fin (n + 1))) (MvPolynomial.X e) = _
  rw [MvPolynomial.aeval_X]

/-! ### §3.A The away-fraction calculus (the val calculus) -/

/-- **THE SAME-DENOMINATOR PRODUCT** — the product of the fractions
`x / f ^ n` and `y / f ^ e` is the fraction `x * y / f ^ (n + e)` (the
`away_mk_mul` twin, `GSTQuadricSmoothness.lean:569-589`). -/
private theorem projAwayMkMul (n : ℕ) (j : Fin (n + 1)) (N e : ℕ)
    (x y : MvPolynomial (Fin (n + 1)) ℂ)
    (hx : x ∈ ProjectiveGrading n (N • 1)) (hy : y ∈ ProjectiveGrading n (e • 1)) :
    HomogeneousLocalization.Away.mk (ProjectiveGrading n)
        (projXOne n j) N x hx *
      HomogeneousLocalization.Away.mk (ProjectiveGrading n)
        (projXOne n j) e y hy =
    HomogeneousLocalization.Away.mk (ProjectiveGrading n)
        (projXOne n j) (N + e) (x * y)
      (by
        have h := SetLike.mul_mem_graded hx hy
        have heq : N • 1 + e • 1 = (N + e) • 1 := by rw [← add_nsmul]
        rwa [heq] at h) := by
  apply HomogeneousLocalization.val_injective
    (𝒜 := ProjectiveGrading n)
    (x := Submonoid.powers (MvPolynomial.X j))
  rw [HomogeneousLocalization.val_mul,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk, Localization.mk_mul]
  refine congrArg (Localization.mk (x * y)) (Subtype.ext ?_)
  simp [pow_add]

/-- **THE SAME-DENOMINATOR SUM** — the sum of two fractions with the same
denominator `f ^ n` is the fraction of the sum (the `away_mk_add` twin,
`GSTQuadricSmoothness.lean:593-609`). -/
private theorem projAwayMkAdd (n : ℕ) (j : Fin (n + 1)) (N : ℕ)
    (x y : MvPolynomial (Fin (n + 1)) ℂ)
    (hx : x ∈ ProjectiveGrading n (N • 1)) (hy : y ∈ ProjectiveGrading n (N • 1)) :
    HomogeneousLocalization.Away.mk (ProjectiveGrading n)
        (projXOne n j) N x hx +
      HomogeneousLocalization.Away.mk (ProjectiveGrading n)
        (projXOne n j) N y hy =
    HomogeneousLocalization.Away.mk (ProjectiveGrading n)
        (projXOne n j) N (x + y)
      (by
        exact (ProjectiveGrading n (N • 1)).add_mem hx hy) := by
  apply HomogeneousLocalization.val_injective
    (𝒜 := ProjectiveGrading n)
    (x := Submonoid.powers (MvPolynomial.X j))
  rw [HomogeneousLocalization.val_add,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk, Localization.add_mk_self]

/-- **THE DEGREE-CAST** — the fraction is invariant under the transport of
the membership proof along an equality of degrees (the `away_mk_cast`
twin, `GSTQuadricSmoothness.lean:613-621`). -/
private theorem projAwayMkCast (n : ℕ) (j : Fin (n + 1))
    {N e : ℕ} (hne : N = e) (x : MvPolynomial (Fin (n + 1)) ℂ)
    (hx : x ∈ ProjectiveGrading n (N • 1)) (hx' : x ∈ ProjectiveGrading n (e • 1)) :
    HomogeneousLocalization.Away.mk (ProjectiveGrading n)
        (projXOne n j) N x hx =
    HomogeneousLocalization.Away.mk (ProjectiveGrading n)
        (projXOne n j) e x hx' := by
  subst hne
  rfl

/-- **THE POWER OF A FRACTION** — the `e`-th power of the fraction `x / f`
is the fraction `x ^ e / f ^ e` (the `mk_pow` twin,
`GSTQuadricSmoothness.lean:673-702`). -/
private theorem projMkPow (n : ℕ) (j : Fin (n + 1))
    (x : MvPolynomial (Fin (n + 1)) ℂ) (hx : x ∈ ProjectiveGrading n (1 • 1))
    (e : ℕ) :
    (HomogeneousLocalization.Away.mk (ProjectiveGrading n)
        (projXOne n j) 1 x hx) ^ e =
    HomogeneousLocalization.Away.mk (ProjectiveGrading n)
        (projXOne n j) e (x ^ e)
      (SetLike.pow_mem_graded e hx) := by
  induction e with
  | zero =>
      apply HomogeneousLocalization.val_injective
        (𝒜 := ProjectiveGrading n)
        (x := Submonoid.powers (MvPolynomial.X j))
      rw [pow_zero, HomogeneousLocalization.val_one,
        HomogeneousLocalization.Away.val_mk, pow_zero]
      rw [show ((⟨(MvPolynomial.X j) ^ 0,
          (Submonoid.mem_powers_iff _ _).mpr ⟨0, rfl⟩⟩ :
          Submonoid.powers (MvPolynomial.X j))) =
          (1 : Submonoid.powers (MvPolynomial.X j)) from
          Subtype.ext (pow_zero _),
        Localization.mk_one]
  | succ e ih =>
      rw [pow_succ, ih,
        projAwayMkMul n j e 1 (x ^ e) x
          (SetLike.pow_mem_graded e hx) hx]
      apply HomogeneousLocalization.val_injective
        (𝒜 := ProjectiveGrading n)
        (x := Submonoid.powers (MvPolynomial.X j))
      rw [HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk,
        show x ^ (e + 1) = x ^ e * x from pow_succ x e]

/-- **THE CONSTANT CASE** — the evaluation of a constant is the chart ring
hom, which IS the fraction `constant / 1` (the `const_eval` twin,
`GSTQuadricSmoothness.lean:638-669`, quotient removed). -/
private theorem projConstEval (n : ℕ) (j : Fin (n + 1)) (c : ℂ) :
    MvPolynomial.aeval (projChartAssign n j) (MvPolynomial.C c) =
    HomogeneousLocalization.Away.mk (ProjectiveGrading n)
      (projXOne n j) 0 (MvPolynomial.C c)
      (projMemSmul
        ((MvPolynomial.mem_homogeneousSubmodule 0 (MvPolynomial.C c)).mpr
          (MvPolynomial.isHomogeneous_C (σ := Fin (n + 1)) (R := ℂ) c))) := by
  rw [MvPolynomial.aeval_C]
  show projChartRingHom n j c = _
  rw [projChartRingHom]
  apply HomogeneousLocalization.val_injective
    (𝒜 := ProjectiveGrading n)
    (x := Submonoid.powers (MvPolynomial.X j))
  show HomogeneousLocalization.val
      (HomogeneousLocalization.fromZeroRingHom (ProjectiveGrading n)
        (Submonoid.powers (MvPolynomial.X j))
        (algebraMap ℂ (ProjectiveGrading n 0) c)) =
    HomogeneousLocalization.val _
  have hconst : (algebraMap ℂ (ProjectiveGrading n 0) c :
      MvPolynomial (Fin (n + 1)) ℂ) =
      MvPolynomial.C c := projHZero n c
  conv_lhs => rw [show HomogeneousLocalization.fromZeroRingHom (ProjectiveGrading n)
      (Submonoid.powers (MvPolynomial.X j))
      (algebraMap ℂ (ProjectiveGrading n 0) c) =
    HomogeneousLocalization.Away.mk (ProjectiveGrading n)
      (projXOne n j) 0
      (algebraMap ℂ (ProjectiveGrading n 0) c : MvPolynomial (Fin (n + 1)) ℂ)
      (algebraMap ℂ (ProjectiveGrading n 0) c).2 from rfl]
  rw [HomogeneousLocalization.Away.val_mk,
    HomogeneousLocalization.Away.val_mk, hconst]

/-- **THE PER-MONOMIAL EVALUATION** — evaluating a monomial at the ratio
assignment is the single fraction `monomial d c / f ^ (d.degree)`, by the
Finsupp induction (the `monomial_eval` twin,
`GSTQuadricSmoothness.lean:707-762`, quotient removed). -/
private theorem projMonomialEval (n : ℕ) (j : Fin (n + 1))
    (d : Fin (n + 1) →₀ ℕ) (c : ℂ) :
    MvPolynomial.aeval (projChartAssign n j) (MvPolynomial.monomial d c) =
    HomogeneousLocalization.Away.mk (ProjectiveGrading n)
      (projXOne n j) d.degree (MvPolynomial.monomial d c)
      (projMemSmul
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
          (MvPolynomial.isHomogeneous_monomial c rfl))) := by
  induction d using Finsupp.induction with
  | zero =>
      exact projConstEval n j c
  | single_add a e d' _ _ ih =>
      have hsplit : MvPolynomial.monomial (Finsupp.single a e + d') c =
          MvPolynomial.X a ^ e * MvPolynomial.monomial d' c :=
        MvPolynomial.monomial_single_add
      have hdeg : (Finsupp.single a e + d').degree = e + d'.degree := by
        rw [map_add, Finsupp.degree_single]
      have hX : projChartAssign n j a =
          HomogeneousLocalization.Away.mk (ProjectiveGrading n)
            (projXOne n j) 1 (MvPolynomial.X a)
            (projXMemSmulOne n a) := rfl
      have hXmem : MvPolynomial.X a ∈ ProjectiveGrading n (1 • 1) :=
        projXMemSmulOne n a
      conv_lhs => rw [hsplit]
      rw [map_mul, map_pow, MvPolynomial.aeval_X, hX, ih,
        projMkPow n j (MvPolynomial.X a) hXmem e,
        projAwayMkMul n j e d'.degree
          (MvPolynomial.X a ^ e)
          (MvPolynomial.monomial d' c)
          (SetLike.pow_mem_graded e hXmem)
          (projMemSmul
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_monomial c rfl))),
        projAwayMkCast n j hdeg
          (MvPolynomial.monomial (Finsupp.single a e + d') c)
          (projMemSmul
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_monomial c rfl)))
          (projMemSmul
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_monomial c hdeg)))]
      apply HomogeneousLocalization.val_injective
        (𝒜 := ProjectiveGrading n)
        (x := Submonoid.powers (MvPolynomial.X j))
      rw [HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk]
      have hnum : MvPolynomial.X a ^ e * MvPolynomial.monomial d' c =
          MvPolynomial.monomial (Finsupp.single a e + d') c := by
        rw [← hsplit]
      rw [hnum]

/-- **THE HOMOGENEOUS EVALUATION, AUXILIARY FORM** — at the
`IsWeightedHomogeneous` form, so the pin's own eliminator applies with a
type-correct motive (the `homogeneous_eval_aux` twin,
`GSTQuadricSmoothness.lean:769-811`, quotient removed). -/
private theorem projHomogeneousEvalAux (n : ℕ) (j : Fin (n + 1))
    (N : ℕ) (s : MvPolynomial (Fin (n + 1)) ℂ)
    (hs : MvPolynomial.IsWeightedHomogeneous (1 : Fin (n + 1) → ℕ) s N) :
    (MvPolynomial.aeval (projChartAssign n j) :
        MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ]
          HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j)) s =
      HomogeneousLocalization.Away.mk (ProjectiveGrading n)
        (projXOne n j) N s (projMemSmul
          ((MvPolynomial.mem_homogeneousSubmodule N s).mpr hs)) := by
  induction hs using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero =>
      rw [map_zero]
      apply HomogeneousLocalization.val_injective
        (𝒜 := ProjectiveGrading n)
        (x := Submonoid.powers (MvPolynomial.X j))
      rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.Away.val_mk,
        Localization.mk_zero]
  | add p q hp hq ihp ihq =>
      rw [map_add, ihp, ihq]
      apply HomogeneousLocalization.val_injective
        (𝒜 := ProjectiveGrading n)
        (x := Submonoid.powers (MvPolynomial.X j))
      rw [HomogeneousLocalization.val_add, HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
        Localization.add_mk_self]
  | monomial d r hr =>
      have hdn : d.degree = N := by
        rw [Finsupp.degree_eq_weight_one]
        exact hr
      rw [projMonomialEval n j d r,
        projAwayMkCast n j hdn
          (MvPolynomial.monomial d r)
          (projMemSmul
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_monomial r rfl)))
          (projMemSmul
            ((MvPolynomial.mem_homogeneousSubmodule N
              (MvPolynomial.monomial d r)).mpr
              (MvPolynomial.isWeightedHomogeneous_monomial 1 d r hr)))]

/-- **THE HOMOGENEOUS EVALUATION LEMMA** — for a homogeneous polynomial `s`
of degree `N`, the evaluation of `s` at the ratio assignment equals the
single fraction `s / f ^ N` (the `homogeneous_eval` twin,
`GSTQuadricSmoothness.lean:817-827`). -/
private theorem projHomogeneousEval (n : ℕ) (j : Fin (n + 1))
    (N : ℕ) (s : MvPolynomial (Fin (n + 1)) ℂ)
    (hs : s ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ N) :
    (MvPolynomial.aeval (projChartAssign n j) :
        MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ]
          HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j)) s =
      HomogeneousLocalization.Away.mk (ProjectiveGrading n)
        (projXOne n j) N s (projMemSmul hs) :=
  projHomogeneousEvalAux n j N s hs

/-! ## §4 The block evaluation and the chart retraction -/

/-- **THE BLOCK ASSIGNMENT** — the dehomogenization assignment `X_j ↦ 1`,
free variables to themselves (the `quadBlockEval` assignment with the
partner branch deleted, `GSTQuadricSmoothness.lean:302-307`). -/
noncomputable def projBlockAssign (n : ℕ) (j : Fin (n + 1)) (a : Fin (n + 1)) :
    MvPolynomial (projFree n j) ℂ :=
  if h : a = j then (1 : MvPolynomial (projFree n j) ℂ)
  else MvPolynomial.X ⟨a, h⟩

/-- **THE BLOCK EVALUATION** — the dehomogenization algebra map (the
`quadBlockEval` twin; no quotient descent is needed at the ambient ring). -/
noncomputable def projBlockEval (n : ℕ) (j : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ]
      MvPolynomial (projFree n j) ℂ :=
  MvPolynomial.aeval (projBlockAssign n j)

/-- **THE SELF-COMPUTATION** — the block evaluation reads `X j` as `1` (the
`quadBlockEval_X_self` twin, `GSTQuadricSmoothness.lean:310-320`). -/
theorem projBlockEvalXSelf (n : ℕ) (j : Fin (n + 1)) :
    projBlockEval n j (MvPolynomial.X j) = 1 := by
  show MvPolynomial.aeval (projBlockAssign n j) (MvPolynomial.X j) = _
  rw [MvPolynomial.aeval_X]
  exact dif_pos rfl

/-- **THE FREE-COMPUTATION** — the block evaluation reads a free variable as
its own free-index variable (the free branch of the quadric
`quadBlockEval_X_free`, `GSTQuadricSmoothness.lean`). -/
theorem projBlockEvalXFree (n : ℕ) (j : Fin (n + 1)) (a : Fin (n + 1))
    (haj : a ≠ j) :
    projBlockEval n j (MvPolynomial.X a) = MvPolynomial.X ⟨a, haj⟩ := by
  show MvPolynomial.aeval (projBlockAssign n j) (MvPolynomial.X a) = _
  rw [MvPolynomial.aeval_X]
  exact dif_neg haj

/-- **THE BLOCK-CHART COMMUTATION AT THE GENERATORS** — the chart map of the
block-evaluated variable is the ratio-assignment evaluation (the
`quadBlock_identity_var` twin). -/
private theorem projBlockIdentityVar (n : ℕ) (j : Fin (n + 1)) (a : Fin (n + 1)) :
    projChartMap n j (projBlockEval n j (MvPolynomial.X a)) =
      projChartAssign n j a := by
  by_cases haj : a = j
  · subst haj
    rw [projBlockEvalXSelf, map_one, projChartAssignSelf]
  · rw [projBlockEvalXFree n j a haj, projChartMapX]

/-- **THE BLOCK-CHART COMMUTATION** — the chart map after the block
evaluation IS the ratio-assignment evaluation (the `quadBlock_identity`
twin, `GSTQuadricSmoothness.lean`'s induction pattern). -/
theorem projBlockIdentity (n : ℕ) (j : Fin (n + 1))
    (t : MvPolynomial (Fin (n + 1)) ℂ) :
    projChartMap n j (projBlockEval n j t) =
      MvPolynomial.aeval (projChartAssign n j) t := by
  have hcomp : (projChartMap n j).toRingHom.comp (projBlockEval n j).toRingHom =
      (MvPolynomial.aeval (projChartAssign n j)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show projChartMap n j (projBlockEval n j (MvPolynomial.C c)) =
        MvPolynomial.aeval (projChartAssign n j) (MvPolynomial.C c)
      have hL : projChartMap n j (projBlockEval n j (MvPolynomial.C c)) =
          algebraMap ℂ (HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j)) c := by
        rw [show (MvPolynomial.C c : MvPolynomial (Fin (n + 1)) ℂ) =
            algebraMap ℂ (MvPolynomial (Fin (n + 1)) ℂ) c from
            congrArg (fun f : ℂ →+* MvPolynomial (Fin (n + 1)) ℂ => f c)
              (MvPolynomial.algebraMap_eq (σ := Fin (n + 1)) (R := ℂ)).symm,
          (projBlockEval n j).commutes c, (projChartMap n j).commutes c]
      rw [hL, MvPolynomial.aeval_C]
    · intro a
      show projChartMap n j (projBlockEval n j (MvPolynomial.X a)) =
        MvPolynomial.aeval (projChartAssign n j) (MvPolynomial.X a)
      rw [MvPolynomial.aeval_X]
      exact projBlockIdentityVar n j a
  calc projChartMap n j (projBlockEval n j t)
      = ((projChartMap n j).toRingHom.comp (projBlockEval n j).toRingHom) t := rfl
    _ = ((MvPolynomial.aeval (projChartAssign n j)).toRingHom) t := by rw [hcomp]
    _ = MvPolynomial.aeval (projChartAssign n j) t := rfl

/-- **THE CHART MAP IS SURJECTIVE** — every chart element is a polynomial in
the free ratios (the `quadChartMap_surjective` twin,
`GSTQuadricSmoothness.lean:1132-1141`; at the ambient ring the fraction's
numerator IS the polynomial — no quotient reflection). -/
theorem projChartMapSurjective (n : ℕ) (j : Fin (n + 1)) :
    Function.Surjective (projChartMap n j) := by
  intro z
  obtain ⟨N, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
    (ProjectiveGrading n) (projXOne n j) z
  have han : a ∈ ProjectiveGrading n N := by rwa [nsmul_one_eq] at ha
  refine ⟨projBlockEval n j a, ?_⟩
  show projChartMap n j (projBlockEval n j a) = _
  rw [projBlockIdentity n j a, projHomogeneousEval n j N a han]

/-- **THE CHART RETRACTION** — the away-chart's retraction onto the free
polynomial algebra: the `Localization.awayLift` of the block evaluation,
through the localization embedding `val` (the `quadChartRetracts` twin,
`GSTQuadricSmoothness.lean:1149-1162`; no quotient descent). -/
noncomputable def projChartRetracts (n : ℕ) (j : Fin (n + 1)) :
    HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j) →+*
      MvPolynomial (projFree n j) ℂ :=
  (Localization.awayLift (projBlockEval n j).toRingHom
      (MvPolynomial.X j)
      (isUnit_iff_exists_inv.mpr ⟨1, by
          show projBlockEval n j (MvPolynomial.X j) * 1 = 1
          rw [mul_one, projBlockEvalXSelf]⟩)).comp
    (algebraMap (HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j))
      (Localization
        (Submonoid.powers (MvPolynomial.X j))))

/-- **THE RETRACTION'S COMPUTATION RULE** — the retraction reads the
fraction `x / f ^ N` as the block evaluation of `x` (the
`quadChartRetracts_mk` twin, `GSTQuadricSmoothness.lean:1167-1179`). -/
theorem projChartRetractsMk (n : ℕ) (j : Fin (n + 1)) (N : ℕ)
    (x : MvPolynomial (Fin (n + 1)) ℂ)
    (hx : x ∈ ProjectiveGrading n (N • 1)) :
    projChartRetracts n j (HomogeneousLocalization.Away.mk (ProjectiveGrading n)
      (projXOne n j) N x hx) = projBlockEval n j x := by
  have hv : (projBlockEval n j).toRingHom (MvPolynomial.X j) * 1 = 1 := by
    show projBlockEval n j (MvPolynomial.X j) * 1 = 1
    rw [mul_one, projBlockEvalXSelf]
  simp only [projChartRetracts, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk]
  rw [Localization.awayLift_mk _ _ _ _ hv N, one_pow, mul_one]
  rfl

/-- **THE RETRACTION OF THE CHART MAP IS THE IDENTITY** — the retraction
reads every chart-map value back to its polynomial (the `quadChart_retract`
twin, `GSTQuadricSmoothness.lean:1185-1223`; the induction only ever meets
the free variables). -/
theorem projChartRetract (n : ℕ) (j : Fin (n + 1))
    (p : MvPolynomial (projFree n j) ℂ) :
    projChartRetracts n j (projChartMap n j p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
      have hmap : projChartMap n j (MvPolynomial.C c) =
          HomogeneousLocalization.fromZeroRingHom (ProjectiveGrading n)
            (Submonoid.powers (MvPolynomial.X j))
            (algebraMap ℂ (ProjectiveGrading n 0) c) := by
        show MvPolynomial.aeval (fun e : projFree n j =>
          projChartAssign n j (e : Fin (n + 1))) (MvPolynomial.C c) = _
        rw [MvPolynomial.aeval_C]
        rfl
      rw [hmap,
        show HomogeneousLocalization.fromZeroRingHom (ProjectiveGrading n)
            (Submonoid.powers (MvPolynomial.X j))
            (algebraMap ℂ (ProjectiveGrading n 0) c) =
          HomogeneousLocalization.Away.mk (ProjectiveGrading n)
            (projXOne n j) 0
            (algebraMap ℂ (ProjectiveGrading n 0) c :
              MvPolynomial (Fin (n + 1)) ℂ)
            (algebraMap ℂ (ProjectiveGrading n 0) c).2 from rfl,
        projChartRetractsMk n j 0 _ _, projHZeroMap n c,
        (projBlockEval n j).commutes c,
        MvPolynomial.algebraMap_eq]
  | add p q hp hq =>
      rw [map_add, map_add, hp, hq]
  | mul_X p e hp =>
      have hchartX := projChartMapX n j e
      have hassign : projChartAssign n j (e : Fin (n + 1)) =
          HomogeneousLocalization.Away.mk (ProjectiveGrading n)
            (projXOne n j) 1
            (MvPolynomial.X (e : Fin (n + 1)))
            (projXMemSmulOne n (e : Fin (n + 1))) := rfl
      rw [map_mul, map_mul, hp, hchartX, hassign,
        projChartRetractsMk n j 1 _ _,
        projBlockEvalXFree n j (e : Fin (n + 1)) e.2]

/-! ## §5 The chart-point classification -/

/-- **THE HONEST CHART-POINT SPACE** — the affine ℂ-points of the chart
`D₊(X j)`: ring homomorphisms of the chart ring that read the chart's
ℂ-structure back to the scalars (the `quadChartPointSpace` twin,
`GSTQuadricPointsGate.lean:206-209`). -/
def projChartPointSpace (n : ℕ) (j : Fin (n + 1)) : Type :=
  { h : HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j) →+* ℂ //
    ∀ c : ℂ, h (projChartRingHom n j c) = c }

/-- **THE EVALUATION RING HOM** — a ℂ-assignment `f` of the free ratios
reads the chart ring (the `quadChartEvalRingHom` twin,
`GSTQuadricChartSections.lean:70-74`). -/
noncomputable def projChartEvalRingHom (n : ℕ) (j : Fin (n + 1))
    (f : projFree n j → ℂ) :
    HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j) →+* ℂ :=
  (MvPolynomial.aeval f).toRingHom.comp (projChartRetracts n j)

/-- **THE EVALUATION IS ℂ-LINEAR** — the `quadChartEval_chartRingHom` twin,
`GSTQuadricChartSections.lean:79-85`. -/
theorem projChartEvalChartRingHom (n : ℕ) (j : Fin (n + 1))
    (f : projFree n j → ℂ) (c : ℂ) :
    projChartEvalRingHom n j f (projChartRingHom n j c) = c := by
  show MvPolynomial.aeval f
      (projChartRetracts n j (projChartRingHom n j c)) = c
  rw [← projChartMapC n j c, projChartRetract, MvPolynomial.aeval_C]
  rfl

/-- **THE EVALUATION CHART POINT** — the evaluation at `f` is a chart point
of `D₊(X j)` (the `quadChartPointSpaceEval` twin,
`GSTQuadricChartSections.lean:90-93`). -/
noncomputable def projChartPointSpaceEval (n : ℕ) (j : Fin (n + 1))
    (f : projFree n j → ℂ) : projChartPointSpace n j where
  val := projChartEvalRingHom n j f
  property := fun c => projChartEvalChartRingHom n j f c

/-- **THE COMP-FORM RECEIPT** — the chart-point property in `RingHom.comp`
form (the `quadChartPointSpace_comp` twin,
`GSTQuadricChartSections.lean:97-101`). -/
theorem projChartPointSpaceComp (n : ℕ) (j : Fin (n + 1))
    (h : projChartPointSpace n j) :
    RingHom.comp h.val (projChartRingHom n j) = RingHom.id ℂ := by
  ext c
  exact h.2 c

/-- **THE CHART-POINT CLASSIFICATION** — a ℂ-point of the ambient chart
ring IS an assignment of the free ratios (the
`quadChartPointSpace_equiv` twin,
`GSTQuadricPointsGate.lean:228-268`). -/
noncomputable def projChartPointSpaceEquiv (n : ℕ) (j : Fin (n + 1)) :
    projChartPointSpace n j ≃ (projFree n j → ℂ) where
  toFun h e := h.val (projChartMap n j (MvPolynomial.X e))
  invFun f :=
    ⟨(MvPolynomial.aeval f).toRingHom.comp (projChartRetracts n j), fun c => by
      show MvPolynomial.aeval f
          (projChartRetracts n j (projChartRingHom n j c)) = c
      rw [← projChartMapC n j c, projChartRetract, MvPolynomial.aeval_C]
      rfl⟩
  left_inv h := by
    apply Subtype.ext
    apply RingHom.ext
    intro y
    obtain ⟨x, hx⟩ := projChartMapSurjective n j y
    subst hx
    have hgen : ∀ p : MvPolynomial (projFree n j) ℂ,
        (MvPolynomial.aeval (fun e => h.val (projChartMap n j (MvPolynomial.X e)))) p =
          h.val (projChartMap n j p) := by
      have hfg : (MvPolynomial.aeval
          (fun e => h.val (projChartMap n j (MvPolynomial.X e)))).toRingHom =
          h.val.comp (projChartMap n j).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          show (MvPolynomial.aeval (fun e => h.val (projChartMap n j (MvPolynomial.X e))))
              (MvPolynomial.C c) = h.val (projChartMap n j (MvPolynomial.C c))
          rw [MvPolynomial.aeval_C, projChartMapC, h.2 c]
          rfl
        · intro e
          show (MvPolynomial.aeval (fun e => h.val (projChartMap n j (MvPolynomial.X e))))
              (MvPolynomial.X e) = h.val (projChartMap n j (MvPolynomial.X e))
          rw [MvPolynomial.aeval_X]
      intro p
      exact congrArg (fun φ : MvPolynomial (projFree n j) ℂ →+* ℂ => φ p) hfg
    show MvPolynomial.aeval _ (projChartRetracts n j (projChartMap n j x)) = _
    rw [projChartRetract]
    exact hgen x
  right_inv f := by
    funext e
    show MvPolynomial.aeval f
        (projChartRetracts n j (projChartMap n j (MvPolynomial.X e))) = _
    rw [projChartRetract, MvPolynomial.aeval_X]

/-! ## §6 The chart sections -/

/-- **THE SECTION-INTO-OPEN** — a morphism from the one-point base whose
preimage of an open is everything factors through that open's scheme
restriction (the green `sectionInto`,
`GSTQuadricChartSections.lean:281-283`). -/
private noncomputable def sectionInto {Y : Scheme} (p : complexBase ⟶ Y)
    (U : Y.Opens) (hpre : p ⁻¹ᵁ U = ⊤) : complexBase ⟶ U.toScheme :=
  (Scheme.topIso complexBase).inv ≫ p.resLE U ⊤ (le_of_eq hpre.symm)

/-- **THE FACTORIZATION RECEIPT** — the green `sectionInto_ι`,
`GSTQuadricChartSections.lean:288-293`. -/
private theorem sectionInto_ι {Y : Scheme} (p : complexBase ⟶ Y)
    (U : Y.Opens) (hpre : p ⁻¹ᵁ U = ⊤) :
    sectionInto p U hpre ≫ U.ι = p := by
  rw [sectionInto, CategoryTheory.Category.assoc, Scheme.Hom.resLE_comp_ι,
    ← CategoryTheory.Category.assoc, Scheme.toIso_inv_ι]
  exact CategoryTheory.Category.id_comp p

/-- **THE PREIMAGE LAW** — the re-derived one-point preimage law (private in
`GSTQuadricChartSections.lean:232`, re-derived verbatim). -/
private theorem complexBasePreimageEqTopOfMem {Y : Scheme}
    (p : complexBase ⟶ Y) (U : Y.Opens)
    (h : ∀ x : complexBase, p.base x ∈ U) : p ⁻¹ᵁ U = ⊤ := by
  apply le_antisymm
  · exact le_top
  · intro x _hx
    first
    | rw [← SetLike.mem_coe]
      simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, SetLike.mem_coe]
      exact h x
    | simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage, SetLike.mem_coe]
      exact h x

/-- **THE CHART POINT-HOM** — a chart point lifts to a morphism from the
complex base into projective n-space (the `quadChartPointHomOf` twin,
`GSTQuadricChartSections.lean:108-112`). -/
noncomputable def projChartPointHomOf (n : ℕ) (j : Fin (n + 1))
    (h : projChartPointSpace n j) : complexBase ⟶ projectiveSpace n :=
  Spec.map (CommRingCat.ofHom h.val) ≫
    Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
      (projXOne n j) zero_lt_one

/-- **THE SECTION PROPERTY** — the chart point-section is a genuine complex
point of projective n-space (the `quadChartPointHomOf_section` calc,
`GSTQuadricChartSections.lean:118-151`, at the ambient chart square). -/
theorem projChartPointHomOfSection (n : ℕ) (j : Fin (n + 1))
    (h : projChartPointSpace n j) :
    projChartPointHomOf n j h ≫ projectiveSpaceToBase n =
      𝟙 complexBase := by
  have hchart : Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
      (projXOne n j) zero_lt_one ≫
      projectiveSpaceToBase n =
      Spec.map (CommRingCat.ofHom (projChartRingHom n j)) :=
    projChartSquare n j
  have hring : (CommRingCat.ofHom (projChartRingHom n j)) ≫
      (CommRingCat.ofHom h.val) =
      CommRingCat.ofHom (RingHom.id ℂ) := by
    apply CommRingCat.hom_ext
    exact projChartPointSpaceComp n j h
  show (Spec.map (CommRingCat.ofHom h.val) ≫
      Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
        (projXOne n j) zero_lt_one) ≫
      projectiveSpaceToBase n = 𝟙 complexBase
  calc (Spec.map (CommRingCat.ofHom h.val) ≫
        Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
          (projXOne n j) zero_lt_one) ≫
        projectiveSpaceToBase n
      = Spec.map (CommRingCat.ofHom h.val) ≫
          (Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
            (projXOne n j) zero_lt_one ≫
            projectiveSpaceToBase n) :=
          CategoryTheory.Category.assoc _ _ _
    _ = Spec.map (CommRingCat.ofHom h.val) ≫
          Spec.map (CommRingCat.ofHom (projChartRingHom n j)) := by rw [hchart]
    _ = Spec.map
          ((CommRingCat.ofHom (projChartRingHom n j)) ≫
            (CommRingCat.ofHom h.val)) :=
          (Spec.map_comp _ _).symm
    _ = Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) := by rw [hring]
    _ = 𝟙 complexBase := Spec.map_id _

/-- **THE CHART POINT-SECTION** — every ℂ-assignment of the free ratios is a
genuine complex point of projective n-space (the `quadChartPointSection`
twin, `GSTQuadricChartSections.lean:156-159`). -/
noncomputable def projChartPointSection (n : ℕ) (j : Fin (n + 1))
    (f : projFree n j → ℂ) : ProjectiveSpacePoint n :=
  ⟨projChartPointHomOf n j (projChartPointSpaceEval n j f),
    projChartPointHomOfSection n j (projChartPointSpaceEval n j f)⟩

/-- **THE SELF-FRACTION BRIDGE** — the green `quadIsLocElem_self`,
`GSTQuadricChartSections.lean:166-176`, verbatim at the ambient grading. -/
private theorem projIsLocElemSelf (n : ℕ) (j : Fin (n + 1)) :
    HomogeneousLocalization.Away.isLocalizationElem
      (projXOne n j) (projXOne n j) = 1 := by
  apply HomogeneousLocalization.val_injective
    (𝒜 := ProjectiveGrading n)
    (x := Submonoid.powers (MvPolynomial.X j))
  simp only [HomogeneousLocalization.Away.isLocalizationElem]
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
  refine Eq.trans ?_ (Localization.mk_self
    (⟨(MvPolynomial.X j) ^ 1,
      (Submonoid.mem_powers_iff _ _).mpr ⟨1, rfl⟩⟩ :
      Submonoid.powers (MvPolynomial.X j)))
  -- the remaining bridge is definitional: the self-fraction's numerator is
  -- the coerced power-element itself (the `Eq.trans` residue of `mk_self`)
  rfl

/-- **THE CRUX** — the away-extension of ANY point of the chart's affine
spectrum lies in the chart's own basic open (the green
`quadAwayι_mem_basicOpen_self`,
`GSTQuadricChartSections.lean:182-212`, verbatim). -/
private theorem projAwayIotaMemBasicOpenSelf (n : ℕ) (j : Fin (n + 1))
    (q₀ : Spec (CommRingCat.of (HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j)))) :
    (Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
      (projXOne n j) zero_lt_one) q₀ ∈
      Proj.basicOpen (ProjectiveGrading n) (MvPolynomial.X j) := by
  have hpre : q₀ ∈ (Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
      (projXOne n j) zero_lt_one) ⁻¹ᵁ
      (Proj.basicOpen (ProjectiveGrading n) (MvPolynomial.X j)) := by
    rw [show (Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
        (projXOne n j) zero_lt_one) ⁻¹ᵁ
        (Proj.basicOpen (ProjectiveGrading n) (MvPolynomial.X j)) =
        PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
          (projXOne n j) (projXOne n j)) from
      Proj.awayι_preimage_basicOpen (𝒜 := ProjectiveGrading n)
        (f := MvPolynomial.X j)
        (f_deg := projXOne n j) (hm := zero_lt_one)
        (g_deg := projXOne n j) (hm' := zero_lt_one)]
    rw [projIsLocElemSelf n j]
    have hmem : ¬(1 : HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j)) ∈ q₀.asIdeal :=
      fun h1 => q₀.isPrime.ne_top ((Ideal.eq_top_iff_one q₀.asIdeal).mpr h1)
    exact hmem
  first
  | rw [← SetLike.mem_coe] at hpre
    simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage,
      SetLike.mem_coe] at hpre
    exact hpre
  | simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage,
      SetLike.mem_coe] at hpre
    exact hpre

/-- **THE CONSTRUCTED SECTION LANDS IN ITS CHART** — the image point of the
chart point-hom lies in the chart's own basic open (the
`quadChartPointHomOf_mem_basicOpen` twin,
`GSTQuadricChartSections.lean:217-227`). -/
theorem projChartPointHomOfMemBasicOpen (n : ℕ) (j : Fin (n + 1))
    (h : projChartPointSpace n j) (x : complexBase) :
    projChartPointHomOf n j h x ∈
      Proj.basicOpen (ProjectiveGrading n) (MvPolynomial.X j) := by
  show (Spec.map (CommRingCat.ofHom h.val) ≫
      Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
        (projXOne n j) zero_lt_one) x ∈
    Proj.basicOpen (ProjectiveGrading n) (MvPolynomial.X j)
  rw [Scheme.Hom.comp_apply]
  exact projAwayIotaMemBasicOpenSelf n j
    ((Spec.map (CommRingCat.ofHom h.val)) x)

/-- **THE PREIMAGE FORM** — the chart leg's hypothesis holds for every
constructed section (the `quadChartPointSection_preimage` twin,
`GSTQuadricChartSections.lean:256-261`). -/
theorem projChartPointSectionPreimage (n : ℕ) (j : Fin (n + 1))
    (f : projFree n j → ℂ) :
    (projChartPointSection n j f).1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) = ⊤ :=
  complexBasePreimageEqTopOfMem _ _
    (fun x => projChartPointHomOfMemBasicOpen n j
      (projChartPointSpaceEval n j f) x)

/-- **THE CHART LEG** — a complex point of projective n-space whose image
lies in the chart territory, restricted to it and carried into the affine
chart through the pinned `Proj.basicOpenIsoSpec` (the `quadChartLeg`
twin, `GSTQuadricChartSections.lean:299-308`). -/
noncomputable def projChartLeg (n : ℕ) (j : Fin (n + 1))
    (p : ProjectiveSpacePoint n)
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) = ⊤) :
    complexBase ⟶ Spec (CommRingCat.of (HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j))) :=
  sectionInto p.1 (Proj.basicOpen (ProjectiveGrading n)
    (MvPolynomial.X j)) hpre ≫
    (Proj.basicOpenIsoSpec (ProjectiveGrading n) (MvPolynomial.X j)
      (projXOne n j) zero_lt_one).hom

/-- **THE CHART LEG'S FACTORIZATION RECEIPT** — the leg composes with the
chart's open immersion back to the section's underlying morphism (the
`quadChartLeg_awayι` twin, `GSTQuadricChartSections.lean:315-348`). -/
theorem projChartLegAwayIota (n : ℕ) (j : Fin (n + 1))
    (p : ProjectiveSpacePoint n)
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) = ⊤) :
    projChartLeg n j p hpre ≫
      Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
        (projXOne n j) zero_lt_one = p.1 := by
  have htri : (Proj.basicOpenIsoSpec (ProjectiveGrading n)
      (MvPolynomial.X j) (projXOne n j) zero_lt_one).hom ≫
    Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
      (projXOne n j) zero_lt_one =
    (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)).ι := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  have hassoc : (sectionInto p.1 (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) hpre ≫
    (Proj.basicOpenIsoSpec (ProjectiveGrading n) (MvPolynomial.X j)
      (projXOne n j) zero_lt_one).hom) ≫
    Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
      (projXOne n j) zero_lt_one =
    sectionInto p.1 (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) hpre ≫
    ((Proj.basicOpenIsoSpec (ProjectiveGrading n) (MvPolynomial.X j)
      (projXOne n j) zero_lt_one).hom ≫
    Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
      (projXOne n j) zero_lt_one) :=
    CategoryTheory.Category.assoc _ _ _
  rw [projChartLeg, hassoc]
  exact Eq.trans
    (congrArg (fun w => sectionInto p.1 (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) hpre ≫ w) htri)
    (sectionInto_ι p.1 (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) hpre)

/-- **THE CHART READING** — the `Spec.homEquiv` ring reading of the chart
leg (the `quadChartReading` twin, `GSTQuadricChartSections.lean:353-361`). -/
noncomputable def projChartReading (n : ℕ) (j : Fin (n + 1))
    (p : ProjectiveSpacePoint n)
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) = ⊤) :
    HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j) →+* ℂ :=
  (Spec.homEquiv (R := CommRingCat.of (HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j)))
      (S := CommRingCat.of ℂ)
    (projChartLeg n j p hpre)).hom

/-- **THE ℂ-LINEARITY (the chart-point membership)** — the reading of a
genuine section is a chart point (the `quadChartReading_mem` calc,
`GSTQuadricChartSections.lean:369-425`, at the ambient chart square). -/
theorem projChartReadingMem (n : ℕ) (j : Fin (n + 1))
    (p : ProjectiveSpacePoint n)
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) = ⊤) :
    ∀ c : ℂ, projChartReading n j p hpre (projChartRingHom n j c) = c := by
  intro c
  have hs : Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
      (projXOne n j) zero_lt_one ≫
      projectiveSpaceToBase n =
      Spec.map (CommRingCat.ofHom (projChartRingHom n j)) :=
    projChartSquare n j
  have h0 : 𝟙 complexBase = p.1 ≫ projectiveSpaceToBase n :=
    show 𝟙 complexBase = p.1 ≫ projectiveSpaceToBase n from p.2.symm
  have hsq : 𝟙 complexBase =
      projChartLeg n j p hpre ≫ Spec.map (CommRingCat.ofHom (projChartRingHom n j)) := by
    calc 𝟙 complexBase = p.1 ≫ projectiveSpaceToBase n := h0
      _ = (projChartLeg n j p hpre ≫
            Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
              (projXOne n j) zero_lt_one) ≫
            projectiveSpaceToBase n := by
          rw [← projChartLegAwayIota n j p hpre]
      _ = projChartLeg n j p hpre ≫
            (Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
              (projXOne n j) zero_lt_one ≫
            projectiveSpaceToBase n) :=
            (CategoryTheory.Category.assoc _ _ _).symm
      _ = projChartLeg n j p hpre ≫
            Spec.map (CommRingCat.ofHom (projChartRingHom n j)) := by rw [hs]
  have hd : (Spec.preimage (R := CommRingCat.of (HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j)))
      (S := CommRingCat.of ℂ) (projChartLeg n j p hpre)) =
      CommRingCat.ofHom (projChartReading n j p hpre) := by
    apply CommRingCat.hom_ext
    rfl
  have hfinal : (CommRingCat.ofHom (projChartRingHom n j)) ≫
      (CommRingCat.ofHom (projChartReading n j p hpre)) = 𝟙 (CommRingCat.of ℂ) := by
    rw [← hd]
    calc (CommRingCat.ofHom (projChartRingHom n j)) ≫
        (Spec.preimage (R := CommRingCat.of (HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j)))
          (S := CommRingCat.of ℂ) (projChartLeg n j p hpre))
        = Spec.preimage (projChartLeg n j p hpre ≫
            Spec.map (CommRingCat.ofHom (projChartRingHom n j))) := by
          rw [Spec.preimage_comp, Spec.preimage_map]
      _ = Spec.preimage (𝟙 complexBase) := by rw [← hsq]
      _ = 𝟙 (CommRingCat.of ℂ) := Spec.preimage_id
  have hring : RingHom.comp (projChartReading n j p hpre) (projChartRingHom n j) =
      RingHom.id ℂ := by
    have h2 : RingHom.comp (projChartReading n j p hpre) (projChartRingHom n j) =
        ((CommRingCat.ofHom (projChartRingHom n j)) ≫
          (CommRingCat.ofHom (projChartReading n j p hpre))).hom := rfl
    rw [h2, hfinal]
    rfl
  have hc : (RingHom.comp (projChartReading n j p hpre) (projChartRingHom n j)) c =
      projChartReading n j p hpre (projChartRingHom n j c) := rfl
  rw [← hc, hring]
  rfl

/-- **THE INDUCED CHART POINT** — the reading of a section paired with its
ℂ-linearity (the `quadChartPointOfSection` twin,
`GSTQuadricChartSections.lean:430-434`). -/
noncomputable def projChartPointOfSection (n : ℕ) (j : Fin (n + 1))
    (p : ProjectiveSpacePoint n)
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) = ⊤) : projChartPointSpace n j :=
  ⟨projChartReading n j p hpre, projChartReadingMem n j p hpre⟩

/-- **THE AFFINE FAITHFULNESS BRIDGE** — the chart leg IS the `Spec.map` of
its own reading (the `quadChartLeg_map` twin,
`GSTQuadricPointsGateDischarge.lean:873-891`). -/
private theorem projChartLegMap (n : ℕ) (j : Fin (n + 1))
    (p : ProjectiveSpacePoint n)
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) = ⊤) :
    projChartLeg n j p hpre =
      Spec.map (CommRingCat.ofHom (projChartReading n j p hpre)) := by
  have h1 : Spec.preimage (R := CommRingCat.of (HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j)))
      (S := CommRingCat.of ℂ) (projChartLeg n j p hpre) =
      CommRingCat.ofHom (projChartReading n j p hpre) := by
    apply CommRingCat.hom_ext
    rfl
  rw [← h1, Spec.map_preimage]

/-- **THE KEY LEMMA (mono-cancellation)** — the chart leg of a
`projChartPointHomOf`-built section is the `Spec.map` of its own ring hom,
by MONO-CANCELLATION on `awayι` (the
`quadChartLeg_eq_of_quadChartPointHomOf` twin,
`GSTQuadricChartSections.lean:443-454`). -/
theorem projChartLegEqOfHomOf (n : ℕ) (j : Fin (n + 1))
    (h : projChartPointSpace n j)
    (hpre : (projChartPointHomOf n j h) ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) = ⊤) :
    projChartLeg n j ⟨projChartPointHomOf n j h,
      projChartPointHomOfSection n j h⟩ hpre =
      Spec.map (CommRingCat.ofHom h.val) := by
  rw [← CategoryTheory.cancel_mono (Proj.awayι (ProjectiveGrading n)
      (MvPolynomial.X j)
      (projXOne n j) zero_lt_one),
    projChartLegAwayIota n j ⟨projChartPointHomOf n j h,
      projChartPointHomOfSection n j h⟩
      hpre]
  rfl

/-- **THE READING OF A CONSTRUCTED CHART POINT-SECTION** — the chart reading
of the section built from a chart point IS that chart point's ring hom
(the `quadChartReading_of_quadChartPointHomOf` twin,
`GSTQuadricChartSections.lean:461-479`). -/
theorem projChartReadingOfHomOf (n : ℕ) (j : Fin (n + 1))
    (h : projChartPointSpace n j)
    (hpre : (projChartPointHomOf n j h) ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) = ⊤) :
    projChartReading n j ⟨projChartPointHomOf n j h,
      projChartPointHomOfSection n j h⟩ hpre =
      h.val := by
  have h1 : (Spec.preimage (R := CommRingCat.of (HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j)))
      (S := CommRingCat.of ℂ) (projChartLeg n j ⟨projChartPointHomOf n j h,
        projChartPointHomOfSection n j h⟩ hpre)) =
      CommRingCat.ofHom (projChartReading n j ⟨projChartPointHomOf n j h,
        projChartPointHomOfSection n j h⟩ hpre) := by
    apply CommRingCat.hom_ext
    rfl
  have h0 : CommRingCat.ofHom (projChartReading n j ⟨projChartPointHomOf n j h,
        projChartPointHomOfSection n j h⟩ hpre) =
      CommRingCat.ofHom h.val := by
    rw [← h1, projChartLegEqOfHomOf n j h hpre, Spec.preimage_map]
  exact congrArg (fun e => e.hom) h0

/-- **THE READING OF A CONSTRUCTED SECTION** — the reading receipt, stated
at the section spelling with a general `hpre` (the
`quadChartReading_section` twin,
`GSTQuadricPointsGateDischarge.lean:319-325`). -/
theorem projChartReadingSection (n : ℕ) (j : Fin (n + 1))
    (f : projFree n j → ℂ)
    (hpre : (projChartPointSection n j f).1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) = ⊤) :
    projChartReading n j (projChartPointSection n j f) hpre =
      projChartEvalRingHom n j f :=
  projChartReadingOfHomOf n j (projChartPointSpaceEval n j f) hpre

/-- **THE INDEX-CONGRUENT READING TRANSPORT** — readings of the chart
assignments at two propositionally equal chart indices agree.  The
dependent-`hpre` transport packaged once, with the index as a VARIABLE, where
`subst` and proof irrelevance discharge it definitionally.  This is the
transport weapon for every index-identifying rewrite downstream (the
scaling invariance and the two gate laws). -/
private theorem projChartReadingAssignIndexCongr {n : ℕ} {j k : Fin (n + 1)}
    (hjk : j = k) (p : ProjectiveSpacePoint n)
    (hprej : p.1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) = ⊤)
    (hprek : p.1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X k)) = ⊤)
    (i : Fin (n + 1)) :
    projChartReading n j p hprej (projChartAssign n j i) =
      projChartReading n k p hprek (projChartAssign n k i) := by
  subst hjk
  rfl

/-! ## §7 The infrastructure of the one-point base and the minimal index -/

/-- **THE ONE-POINT RECEIPT** — `complexBase = Spec ℂ` is a single point
(the `complexBase_subsingleton` twin,
`GSTQuadricPointsGateDischarge.lean:111-121`). -/
private theorem complexBaseSubsingleton : Subsingleton complexBase := by
  refine ⟨fun x y => ?_⟩
  have hbot : ∀ z : complexBase, z.asIdeal = ⊥ := by
    intro z
    rcases Ideal.eq_bot_or_top z.asIdeal with h | h
    · exact h
    · exact absurd h z.isPrime.ne_top
  exact PrimeSpectrum.ext (by rw [hbot x, hbot y])

/-- **THE BASE POINT** — the unique point of the one-point base: the zero
prime of the field, constructed through the pin's `Ideal.bot_prime`
(`RingTheory_Ideal_Prime.lean:96`) at the vintage's `PrimeSpectrum`-carrier
of `Spec (CommRingCat.of ℂ)`. -/
private noncomputable def complexBasePoint : complexBase :=
  (⟨⊥, Ideal.bot_prime⟩ : PrimeSpectrum (CommRingCat.of ℂ))

open Classical in
private theorem exists_fin_min {n : ℕ} (p : Fin n → Prop) (h : ∃ i, p i) :
    ∃ i₀ : Fin n, p i₀ ∧ ∀ j, p j → i₀ ≤ j := by
  have hP : ∃ k : ℕ, ∃ hk : k < n, p ⟨k, hk⟩ := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i.val, i.isLt, hi⟩
  obtain ⟨hk₀', hp₀⟩ := Nat.find_spec hP
  refine ⟨⟨Nat.find hP, hk₀'⟩, hp₀, fun j hj => ?_⟩
  have hnot : ¬ (j : ℕ) < Nat.find hP := fun hlt =>
    Nat.find_min hP hlt ⟨j.isLt, hj⟩
  have hco : (⟨Nat.find hP, hk₀'⟩ : Fin n).val = Nat.find hP := rfl
  rw [Fin.le_def, hco]
  omega

open Classical in
/-- The choice of the minimal witness (the `finMin` twin,
`GSTQuadricPointsGateDischarge.lean:162-163`). -/
private noncomputable def finMin {n : ℕ} (p : Fin n → Prop) (h : ∃ i, p i) : Fin n :=
  (exists_fin_min p h).choose

private theorem finMinSpec {n : ℕ} (p : Fin n → Prop) (h : ∃ i, p i) :
    p (finMin p h) ∧ ∀ j, p j → finMin p h ≤ j :=
  (exists_fin_min p h).choose_spec

private theorem finMinUnique {n : ℕ} (p : Fin n → Prop) (h : ∃ i, p i) (i₀ : Fin n)
    (h₀ : p i₀ ∧ ∀ j, p j → i₀ ≤ j) : finMin p h = i₀ :=
  Fin.le_antisymm ((finMinSpec p h).2 i₀ h₀.1) (h₀.2 (finMin p h) (finMinSpec p h).1)

/-! ## §8 The membership↔reading bridge (GAP-C at the ambient grading) -/

/-- **THE AFFINE BASICOPEN MEMBERSHIP** (bridge 4 of the quadric assembly,
`GSTQuadricPointsGateDischarge.lean:523-526`). -/
private theorem psMemBasicOpen {R : Type*} [CommRing R]
    (q : PrimeSpectrum R) (s : R) :
    q ∈ PrimeSpectrum.basicOpen s ↔ s ∉ q.asIdeal :=
  Iff.rfl

/-- **THE BASE POINT'S IDEAL IS ZERO** (the one-point base receipt,
`GSTQuadricPointsGateDischarge.lean:531-535`). -/
private theorem complexBasePointAsIdeal :
    complexBasePoint.asIdeal = ⊥ := by
  rcases Ideal.eq_bot_or_top complexBasePoint.asIdeal with h | h
  · exact h
  · exact absurd h complexBasePoint.isPrime.ne_top

/-- **THE ISLOCELEM-EQUALS-ASSIGN BRIDGE** (bridge 5, the
`isLocElem_eq_chartAssign` twin,
`GSTQuadricPointsGateDischarge.lean:557-567`). -/
private theorem projIsLocElemEqChartAssign (n : ℕ) (j i : Fin (n + 1)) :
    HomogeneousLocalization.Away.isLocalizationElem
      (projXOne n j) (projXOne n i) =
    projChartAssign n j i := by
  apply HomogeneousLocalization.val_injective
    (𝒜 := ProjectiveGrading n)
    (x := Submonoid.powers (MvPolynomial.X j))
  simp only [HomogeneousLocalization.Away.isLocalizationElem]
  rw [HomogeneousLocalization.Away.val_mk]
  exact congrFun (congrArg Localization.mk
    (pow_one (MvPolynomial.X i))) _

/-- **THE AWAY-TRANSPORT** (bridge 6, the `quadAway_membership_iff` twin,
`GSTQuadricPointsGateDischarge.lean:576-673`) — the membership of the
`i`-th variable in the away-extended point's homogeneous ideal ↔ the chart
assignment's membership in the chart point's ideal. -/
private theorem projAwayMembershipIff (n : ℕ) (j : Fin (n + 1))
    (q₀ : Spec (CommRingCat.of (HomogeneousLocalization.Away (ProjectiveGrading n) (MvPolynomial.X j)))) (i : Fin (n + 1)) :
    MvPolynomial.X i ∈
      (Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
        (projXOne n j) zero_lt_one q₀).asHomogeneousIdeal.toIdeal ↔
    projChartAssign n j i ∈ q₀.asIdeal := by
  constructor
  · intro hmem
    have hbot : ¬(Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
        (projXOne n j) zero_lt_one q₀ ∈
        Proj.basicOpen (ProjectiveGrading n) (MvPolynomial.X i)) := by
      intro hq
      rw [Proj.mem_basicOpen] at hq
      exact hq (HomogeneousIdeal.mem_iff.mp hmem)
    have hq₀ : ¬(q₀ ∈ (Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
        (projXOne n j) zero_lt_one) ⁻¹ᵁ
        (Proj.basicOpen (ProjectiveGrading n) (MvPolynomial.X i))) := by
      intro hq
      first
      | rw [← SetLike.mem_coe] at hq
        simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage,
          SetLike.mem_coe] at hq
        rw [show (Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
            (projXOne n j) zero_lt_one).base q₀ =
            (Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
              (projXOne n j) zero_lt_one) q₀ from rfl] at hq
        exact hbot hq
      | simp only [TopologicalSpace.Opens.map_coe, Set.mem_preimage,
          SetLike.mem_coe] at hq
        rw [show (Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
            (projXOne n j) zero_lt_one).base q₀ =
            (Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
              (projXOne n j) zero_lt_one) q₀ from rfl] at hq
        exact hbot hq
    rw [show (Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
        (projXOne n j) zero_lt_one) ⁻¹ᵁ
        (Proj.basicOpen (ProjectiveGrading n) (MvPolynomial.X i)) =
        PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
          (projXOne n j) (projXOne n i)) from
      Proj.awayι_preimage_basicOpen (𝒜 := ProjectiveGrading n)
        (f := MvPolynomial.X j)
        (f_deg := projXOne n j) (hm := zero_lt_one)
        (g_deg := projXOne n i) (hm' := zero_lt_one)] at hq₀
    by_contra hne
    rw [projIsLocElemEqChartAssign n j i] at hq₀
    have hiff := psMemBasicOpen q₀ (projChartAssign n j i)
    exact hq₀ (hiff.mpr hne)
  · intro hmem
    have h1 : (HomogeneousLocalization.Away.isLocalizationElem
        (projXOne n j) (projXOne n i)) ∈
        q₀.asIdeal := by
      rw [projIsLocElemEqChartAssign n j i]
      exact hmem
    have h2 : ¬(q₀ ∈ PrimeSpectrum.basicOpen
        (HomogeneousLocalization.Away.isLocalizationElem
          (projXOne n j) (projXOne n i))) := by
      intro hq
      have hiff := psMemBasicOpen q₀
        (HomogeneousLocalization.Away.isLocalizationElem
          (projXOne n j) (projXOne n i))
      exact (hiff.mp hq) h1
    rw [← show (Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
        (projXOne n j) zero_lt_one) ⁻¹ᵁ
        (Proj.basicOpen (ProjectiveGrading n) (MvPolynomial.X i)) =
        PrimeSpectrum.basicOpen (HomogeneousLocalization.Away.isLocalizationElem
          (projXOne n j) (projXOne n i)) from
      Proj.awayι_preimage_basicOpen (𝒜 := ProjectiveGrading n)
        (f := MvPolynomial.X j)
        (f_deg := projXOne n j) (hm := zero_lt_one)
        (g_deg := projXOne n i) (hm' := zero_lt_one)] at h2
    have h3 : ¬((Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
        (projXOne n j) zero_lt_one).base q₀ ∈
        Proj.basicOpen (ProjectiveGrading n)
          (MvPolynomial.X i)) := by
      intro hq
      apply h2
      rw [← SetLike.mem_coe, ← Set.mem_preimage,
        ← TopologicalSpace.Opens.map_coe] at hq
      exact hq
    have h4 : ¬(MvPolynomial.X i ∉
        (Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
          (projXOne n j) zero_lt_one q₀).asHomogeneousIdeal) := by
      intro hne
      apply h3
      rw [show (Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
          (projXOne n j) zero_lt_one).base q₀ =
          (Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
            (projXOne n j) zero_lt_one) q₀ from rfl]
      rw [Proj.mem_basicOpen]
      exact hne
    exact HomogeneousIdeal.mem_iff.mpr (Classical.byContradiction h4)

/-- **THE LEG POINT'S IDEAL** (bridge 3, the
`quadChartLeg_apply_ideal_comap` twin,
`GSTQuadricPointsGateDischarge.lean:542-551`). -/
private theorem projChartLegApplyIdealComap (n : ℕ) (j : Fin (n + 1))
    (p : ProjectiveSpacePoint n)
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) = ⊤)
    (x : complexBase) :
    ((projChartLeg n j p hpre) x).asIdeal =
      Ideal.comap (projChartReading n j p hpre) x.asIdeal := by
  rw [projChartLegMap n j p hpre]
  exact show (PrimeSpectrum.comap (projChartReading n j p hpre) x).asIdeal =
    Ideal.comap (projChartReading n j p hpre) x.asIdeal from rfl

/-! ## §9 The forward map (the minimal covering chart) -/

/-- **THE COVERING PREDICATE** — the image point of `p` (at the one base
point) lies in the chart-`j` territory (the `quadricCovering` twin,
`GSTQuadricPointsGateDischarge.lean:728-731`). -/
private def projCovering (n : ℕ) (p : ProjectiveSpacePoint n)
    (j : Fin (n + 1)) : Prop :=
  projPointImage n p complexBasePoint ∈
    Proj.basicOpen (ProjectiveGrading n) (MvPolynomial.X j)

private theorem projCoveringExists (n : ℕ) (p : ProjectiveSpacePoint n) :
    ∃ j, projCovering n p j :=
  projComplexPointCoverBasicOpen n p complexBasePoint

/-- **THE MEMBERSHIP SPREAD** — the membership at the one base point spreads
to the whole (one-point) base (the `quadHpre_of_covering` twin,
`GSTQuadricPointsGateDischarge.lean:739-749`). -/
private theorem projHpreOfCovering (n : ℕ) (p : ProjectiveSpacePoint n)
    (j : Fin (n + 1)) (hj : projCovering n p j) :
    p.1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) = ⊤ := by
  apply complexBasePreimageEqTopOfMem
  intro x
  have hx : p.1 x = p.1 complexBasePoint :=
    congrArg (fun y => p.1 y) (Subsingleton.elim x complexBasePoint)
  rw [hx]
  exact hj

/-- **THE MINIMAL COVERING CHART** — the deterministic chart index of a
section (the `quadricPointsGateCoverIndex` twin,
`GSTQuadricPointsGateDischarge.lean:754-756`). -/
private noncomputable def projCoverIndex (n : ℕ)
    (p : ProjectiveSpacePoint n) : Fin (n + 1) :=
  finMin (projCovering n p) (projCoveringExists n p)

private theorem projCoverIndexCovering (n : ℕ)
    (p : ProjectiveSpacePoint n) :
    projCovering n p (projCoverIndex n p) :=
  (finMinSpec _ _).1

private theorem projCoverIndexMin (n : ℕ) (p : ProjectiveSpacePoint n)
    (i : Fin (n + 1)) (hi : projCovering n p i) :
    projCoverIndex n p ≤ i :=
  (finMinSpec _ _).2 i hi

/-- **THE CHART-`j` DATA OF A SECTION** — its reading of the chart map's
free variables (the `quadDataOf` twin,
`GSTQuadricPointsGateDischarge.lean:771-776`). -/
private noncomputable def projDataOf (n : ℕ) (j : Fin (n + 1))
    (p : ProjectiveSpacePoint n)
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) = ⊤) :
    projFree n j → ℂ :=
  fun e => projChartReading n j p hpre (projChartMap n j (MvPolynomial.X e))

/-- **THE FORWARD CONE AT A CHART** — the homogeneous coordinate vector of a
section, read through chart `j`: free indices give the ratio readings, the
own index gives `1` (the `quadricForwardConeAt` twin with the isotropy
conjunct DELETED, `GSTQuadricPointsGateDischarge.lean:783-794`). -/
private noncomputable def projForwardConeAt (n : ℕ)
    (p : ProjectiveSpacePoint n)
    (j : Fin (n + 1))
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) = ⊤) : projectiveCone n where
  val := fun i => projChartReading n j p hpre (projChartAssign n j i)
  property := by
    refine Function.ne_iff.mpr ⟨j, ?_⟩
    show projChartReading n j p hpre (projChartAssign n j j) ≠ 0
    rw [projChartAssignSelf, map_one]
    exact one_ne_zero

/-- The forward cone (at the minimal covering chart). -/
private noncomputable def projHpre (n : ℕ) (p : ProjectiveSpacePoint n) :
    p.1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X (projCoverIndex n p))) = ⊤ :=
  projHpreOfCovering n p _ (projCoverIndexCovering n p)

private noncomputable def projForwardCone (n : ℕ)
    (p : ProjectiveSpacePoint n) : projectiveCone n :=
  projForwardConeAt n p (projCoverIndex n p) (projHpre n p)

/-- **THE FORWARD MAP** — a complex point of projective n-space maps to the
`ℂ*`-line of its homogeneous coordinate vector, read through the minimal
covering chart (the `quadricPointsGateForward` twin,
`GSTQuadricPointsGateDischarge.lean:809-811`). -/
noncomputable def projForward (n : ℕ) (p : ProjectiveSpacePoint n) :
    projectiveConeSpace n :=
  Quotient.mk (projectiveConeSetoid n) (projForwardCone n p)

/-! ## §10 The backward map (the minimal nonzero coordinate) -/

/-- **THE CONE'S NONVANISHING WITNESS** — a nonzero cone vector has a
nonzero coordinate (self-contained: the funext contrapositive). -/
private theorem cone_nonzero_exists (n : ℕ) (x : projectiveCone n) :
    ∃ a : Fin (n + 1), x.val a ≠ 0 := by
  by_contra hcon
  simp only [not_exists] at hcon
  exact x.2 (funext fun a => not_not.mp (hcon a))

/-- **THE CONE'S NONZERO PREDICATE** — the named form (the named-predicate
discipline of `projCovering`: higher-order unification against a named def,
never an anonymous lambda). -/
private def projConeNonzero (n : ℕ) (x : projectiveCone n) : Fin (n + 1) → Prop :=
  fun i => x.val i ≠ 0

/-- **THE CONE'S MINIMAL NONZERO INDEX** — the deterministic chart index of
a cone point (the `quadricPointsGateConeIndex` twin,
`GSTQuadricPointsGateDischarge.lean:817-819`). -/
private noncomputable def projConeIndex (n : ℕ) (x : projectiveCone n) :
    Fin (n + 1) :=
  finMin (projConeNonzero n x) (cone_nonzero_exists n x)

private theorem projConeIndexSpec (n : ℕ) (x : projectiveCone n) :
    x.val (projConeIndex n x) ≠ 0 ∧
      ∀ j, x.val j ≠ 0 → projConeIndex n x ≤ j :=
  finMinSpec (projConeNonzero n x) (cone_nonzero_exists n x)

/-- **THE RATIOS** — the free chart data of a cone line at its own minimal
nonzero index (the `quadricPointsGateConeRatios` twin,
`GSTQuadricPointsGateDischarge.lean:828-830`). -/
private noncomputable def projConeRatios (n : ℕ) (x : projectiveCone n) :
    projFree n (projConeIndex n x) → ℂ :=
  fun e => x.val (e : Fin (n + 1)) / x.val (projConeIndex n x)

/-! ## §11 The reconstruction (the key lemma) -/

/-- **THE READING IS THE EVALUATION** — the chart reading of a section
equals the evaluation ring hom at the section's own chart data (the
`quadChartReading_eq_eval` twin,
`GSTQuadricPointsGateDischarge.lean:898-925`). -/
private theorem projChartReadingEqEval (n : ℕ) (j : Fin (n + 1))
    (p : ProjectiveSpacePoint n)
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) = ⊤) :
    projChartReading n j p hpre = projChartEvalRingHom n j (projDataOf n j p hpre) := by
  have hcomp : (projChartReading n j p hpre).comp (projChartMap n j).toRingHom =
      (MvPolynomial.aeval (projDataOf n j p hpre)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show projChartReading n j p hpre (projChartMap n j (MvPolynomial.C c)) =
        MvPolynomial.aeval (projDataOf n j p hpre) (MvPolynomial.C c)
      rw [projChartMapC, projChartReadingMem n j p hpre c,
        MvPolynomial.aeval_C]
      rfl
    · intro e
      show projChartReading n j p hpre (projChartMap n j (MvPolynomial.X e)) =
        MvPolynomial.aeval (projDataOf n j p hpre) (MvPolynomial.X e)
      rw [MvPolynomial.aeval_X]
      rfl
  apply RingHom.ext
  intro y
  obtain ⟨q, hq⟩ := projChartMapSurjective n j y
  subst hq
  show projChartReading n j p hpre (projChartMap n j q) =
    MvPolynomial.aeval (projDataOf n j p hpre)
      (projChartRetracts n j (projChartMap n j q))
  rw [projChartRetract]
  exact congrArg (fun φ : MvPolynomial (projFree n j) ℂ →+* ℂ => φ q) hcomp

/-- **THE RECONSTRUCTION** — a section whose image lies in chart `j` IS the
section rebuilt from its own chart-`j` data (the
`quadChartPointSection_of_section` twin,
`GSTQuadricPointsGateDischarge.lean:933-944`). -/
theorem projChartPointSectionOfSection (n : ℕ) (j : Fin (n + 1))
    (p : ProjectiveSpacePoint n)
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) = ⊤) :
    projChartPointSection n j (projDataOf n j p hpre) = p := by
  apply Subtype.ext
  show Spec.map (CommRingCat.ofHom
      (projChartEvalRingHom n j (projDataOf n j p hpre))) ≫
    Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
      (projXOne n j) zero_lt_one = p.1
  rw [← projChartReadingEqEval n j p hpre,
    ← projChartLegAwayIota n j p hpre, projChartLegMap n j p hpre]

/-! ## §12 The two laws -/

/-- **THE MEMBERSHIP↔READING BRIDGE** (GAP-C at the ambient grading) — for
a section covered by chart `j` (with reading `ψ`), the image point lies in
the chart-`i` territory exactly when the `i`-th chart reading is nonzero
(the `quadChart_membership_iff` twin,
`GSTQuadricPointsGateDischarge.lean:687-722`). -/
private theorem projChartMembershipIff (n : ℕ) (j : Fin (n + 1))
    (p : ProjectiveSpacePoint n)
    (hpre : p.1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X j)) = ⊤)
    (i : Fin (n + 1)) :
    projPointImage n p complexBasePoint ∈
        Proj.basicOpen (ProjectiveGrading n) (MvPolynomial.X i) ↔
      projChartReading n j p hpre (projChartAssign n j i) ≠ 0 := by
  have hpt : (Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
      (projXOne n j) zero_lt_one
      ((projChartLeg n j p hpre) complexBasePoint)).asHomogeneousIdeal =
      (projPointImage n p complexBasePoint).asHomogeneousIdeal := by
    have h0 : (projChartLeg n j p hpre ≫
        Proj.awayι (ProjectiveGrading n) (MvPolynomial.X j)
          (projXOne n j) zero_lt_one) complexBasePoint =
        projPointImage n p complexBasePoint :=
      congrArg (fun φ => φ complexBasePoint) (projChartLegAwayIota n j p hpre)
    rw [Scheme.Hom.comp_apply] at h0
    exact congrArg (fun z => z.asHomogeneousIdeal) h0
  rw [Proj.mem_basicOpen, ← hpt, ← HomogeneousIdeal.mem_iff]
  rw [projAwayMembershipIff n j _ i,
    projChartLegApplyIdealComap n j p hpre complexBasePoint,
    complexBasePointAsIdeal]
  constructor
  · intro hmem
    rw [Ideal.mem_comap, Ideal.mem_bot] at hmem
    exact hmem
  · intro hzero
    intro hin
    rw [Ideal.mem_comap, Ideal.mem_bot] at hin
    exact hzero hin

/-- **THE WORKHORSE: THE CONE COORDINATES OF A CONSTRUCTED SECTION** — for a
cone point `x` with minimal nonzero index `j₀` and ratios `f`, the
section's chart readings are exactly the rescaled coordinates
`x_i / x_{j₀}` (the `quadSectionCoords` twin with the partner case
DELETED — the ambient cone has no equation,
`GSTQuadricPointsGateDischarge.lean:954-1065`). -/
private theorem projSectionCoords (n : ℕ) (x : projectiveCone n) :
    ∀ i, projChartEvalRingHom n (projConeIndex n x)
        (projConeRatios n x) (projChartAssign n
          (projConeIndex n x) i) =
      x.val i / x.val (projConeIndex n x) := by
  have hj₀ne : x.val (projConeIndex n x) ≠ 0 :=
    (projConeIndexSpec n x).1
  intro i
  by_cases hij : i = projConeIndex n x
  · rw [hij, projChartAssignSelf, map_one, div_self hj₀ne]
  · have hmk : projChartAssign n (projConeIndex n x) i =
        HomogeneousLocalization.Away.mk (ProjectiveGrading n)
          (projXOne n (projConeIndex n x)) 1
          (MvPolynomial.X i)
          (projXMemSmulOne n i) := rfl
    show MvPolynomial.aeval (projConeRatios n x)
        (projChartRetracts n (projConeIndex n x)
          (projChartAssign n (projConeIndex n x) i)) = _
    rw [hmk, projChartRetractsMk n (projConeIndex n x) 1
          (MvPolynomial.X i) (projXMemSmulOne n i),
      projBlockEvalXFree n (projConeIndex n x) i hij,
      MvPolynomial.aeval_X]
    rfl

/-- **THE SECTION CONGRUENCE** — the chart point-section is reflexive in
its data argument (the homogeneous congruence at a FIXED chart index; the
LAW-L transport's composition piece). -/
private theorem projSection_congr {n : ℕ} {j : Fin (n + 1)}
    {f g : projFree n j → ℂ}
    (h : f = g) :
    projChartPointSection n j f = projChartPointSection n j g := by
  rw [h]

/-- **THE SCALING INVARIANCE** — the section construction is invariant on
the `ℂ*`-line: cone points on one line have equal minimal nonzero indices,
and the ratio data at the transported chart agree by the `c`-cancellation
(the reconstruction route: the section of the line is rebuilt from its own
chart data at both charts). -/
private theorem coneSectionSmul (n : ℕ) (x y : projectiveCone n)
    (hxy : projectiveScaling n x y) :
    projChartPointSection n (projConeIndex n x)
        (projConeRatios n x) =
      projChartPointSection n (projConeIndex n y)
        (projConeRatios n y) := by
  obtain ⟨c, hc, hy⟩ := hxy
  have hval : ∀ i, y.val i = c * x.val i := fun i => by
    rw [hy]; simp [Pi.smul_apply, smul_eq_mul]
  have hjxne : x.val (projConeIndex n x) ≠ 0 :=
    (projConeIndexSpec n x).1
  have hidx : projConeIndex n y = projConeIndex n x :=
    finMinUnique _ _ _ ⟨(by
        show y.val (projConeIndex n x) ≠ 0
        rw [hval]
        exact mul_ne_zero hc (projConeIndexSpec n x).1),
      fun j hj => (projConeIndexSpec n x).2 j (by
        show x.val j ≠ 0
        by_contra h0
        exact (mul_ne_zero_iff.mp (by rw [← hval]; exact hj)).2 h0)⟩
  -- the section built from `x`, covered by both (propositionally equal) charts
  have hpreX : (projChartPointSection n (projConeIndex n x)
      (projConeRatios n x)).1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X (projConeIndex n x))) = ⊤ :=
    projChartPointSectionPreimage n (projConeIndex n x) (projConeRatios n x)
  have hpreY : (projChartPointSection n (projConeIndex n x)
      (projConeRatios n x)).1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X (projConeIndex n y))) = ⊤ := by
    rw [hidx]
    exact hpreX
  -- the chart data of that section at the y-chart is exactly the y-ratios
  have hdata : projDataOf n (projConeIndex n y)
      (projChartPointSection n (projConeIndex n x)
        (projConeRatios n x)) hpreY = projConeRatios n y := by
    funext e
    show projChartReading n (projConeIndex n y)
        (projChartPointSection n (projConeIndex n x)
          (projConeRatios n x)) hpreY
        (projChartMap n (projConeIndex n y) (MvPolynomial.X e)) =
      projConeRatios n y e
    rw [projChartMapX,
      ← projChartReadingAssignIndexCongr hidx.symm
        (projChartPointSection n (projConeIndex n x)
          (projConeRatios n x)) hpreX hpreY (e : Fin (n + 1)),
      projChartReadingSection n (projConeIndex n x)
        (projConeRatios n x) hpreX,
      projSectionCoords n x (e : Fin (n + 1))]
    have hxidx : x.val (projConeIndex n y) =
        x.val (projConeIndex n x) := by rw [hidx]
    show x.val (e : Fin (n + 1)) / x.val (projConeIndex n x) =
      y.val (e : Fin (n + 1)) / y.val (projConeIndex n y)
    rw [hval (e : Fin (n + 1)), hval (projConeIndex n y), hxidx]
    field_simp
  -- the reconstruction at the y-chart rebuilds the x-section
  have hrec : projChartPointSection n (projConeIndex n y)
      (projDataOf n (projConeIndex n y)
        (projChartPointSection n (projConeIndex n x)
          (projConeRatios n x)) hpreY) =
      projChartPointSection n (projConeIndex n x)
        (projConeRatios n x) :=
    projChartPointSectionOfSection n (projConeIndex n y)
      (projChartPointSection n (projConeIndex n x)
        (projConeRatios n x)) hpreY
  rw [← hrec, ← hdata]

/-- **THE BACKWARD MAP** — a cone line maps to the section built from its
ratios at its own minimal nonzero index (the `Quotient.lift` of the green
`projChartPointSection`). -/
noncomputable def projGateSection (n : ℕ) :
    projectiveConeSpace n → ProjectiveSpacePoint n :=
  Quotient.lift
    (fun x => projChartPointSection n (projConeIndex n x)
      (projConeRatios n x))
    (fun x y hxy => coneSectionSmul n x y hxy)

/-- **LAW-L (the left inverse)** — every section is the section built from
the forward coordinate's own data (the
`quadricPointsGateSection_quadricPointsGateForward` twin,
`GSTQuadricPointsGateDischarge.lean:1072-1118`). -/
theorem projGateSectionProjForward (n : ℕ) (p : ProjectiveSpacePoint n) :
    projGateSection n (projForward n p) = p := by
  have hone : (projForwardCone n p).val
      (projCoverIndex n p) = 1 := by
    show projChartReading n (projCoverIndex n p) p
        (projHpre n p)
        (projChartAssign n (projCoverIndex n p)
          (projCoverIndex n p)) = 1
    rw [projChartAssignSelf, map_one]
  have hidx : projConeIndex n (projForwardCone n p) =
      projCoverIndex n p := by
    refine finMinUnique _ _ _ ⟨?_, fun j hjne => ?_⟩
    · show (projForwardCone n p).val (projCoverIndex n p) ≠ 0
      rw [hone]
      exact one_ne_zero
    · have hcover : projCovering n p j := by
        show projPointImage n p complexBasePoint ∈
          Proj.basicOpen (ProjectiveGrading n) (MvPolynomial.X j)
        exact (projChartMembershipIff n (projCoverIndex n p) p
          (projHpre n p) j).mpr hjne
      exact projCoverIndexMin n p j hcover
  -- the covering membership transported to the cone's own index
  have hcover' : projCovering n p (projConeIndex n (projForwardCone n p)) := by
    rw [hidx]
    exact projCoverIndexCovering n p
  have hpre' := projHpreOfCovering n p _ hcover'
  have hsec : projChartPointSection n (projConeIndex n (projForwardCone n p))
      (projConeRatios n (projForwardCone n p)) =
      projChartPointSection n (projConeIndex n (projForwardCone n p))
        (projDataOf n (projConeIndex n (projForwardCone n p)) p hpre') := by
    apply projSection_congr
    funext e
    show projChartReading n (projCoverIndex n p) p (projHpre n p)
        (projChartAssign n (projCoverIndex n p) (e : Fin (n + 1))) /
      projChartReading n (projCoverIndex n p) p (projHpre n p)
        (projChartAssign n (projCoverIndex n p)
          (projConeIndex n (projForwardCone n p))) =
      projChartReading n (projConeIndex n (projForwardCone n p)) p hpre'
        (projChartMap n (projConeIndex n (projForwardCone n p))
          (MvPolynomial.X e))
    have hassign : projChartAssign n (projCoverIndex n p)
        (projConeIndex n (projForwardCone n p)) = 1 := by
      rw [hidx, projChartAssignSelf]
    rw [projChartMapX,
      ← projChartReadingAssignIndexCongr hidx.symm p (projHpre n p) hpre'
        (e : Fin (n + 1)),
      hassign, map_one, div_one]
  calc projGateSection n (projForward n p)
      = projChartPointSection n
          (projConeIndex n (projForwardCone n p))
          (projConeRatios n (projForwardCone n p)) := rfl
    _ = p := by
        rw [hsec, projChartPointSectionOfSection n
          (projConeIndex n (projForwardCone n p)) p hpre']

/-- **LAW-R (the right inverse)** — every cone line round-trips (the
`quadricPointsGateForward_quadricPointsGateSection` twin,
`GSTQuadricPointsGateDischarge.lean:1125-1219`). -/
theorem projForwardProjGateSection (n : ℕ) (q : projectiveConeSpace n) :
    projForward n (projGateSection n q) = q := by
  refine Quotient.inductionOn q ?_
  intro x
  have hj₀ne : x.val (projConeIndex n x) ≠ 0 :=
    (projConeIndexSpec n x).1
  have hpreS : (projChartPointSection n (projConeIndex n x)
      (projConeRatios n x)).1 ⁻¹ᵁ (Proj.basicOpen (ProjectiveGrading n)
      (MvPolynomial.X (projConeIndex n x))) = ⊤ :=
    projChartPointSectionPreimage n (projConeIndex n x)
      (projConeRatios n x)
  have hread : projChartReading n (projConeIndex n x)
      (projChartPointSection n (projConeIndex n x)
        (projConeRatios n x)) hpreS =
      projChartEvalRingHom n (projConeIndex n x)
        (projConeRatios n x) :=
    projChartReadingSection n (projConeIndex n x)
      (projConeRatios n x) hpreS
  have hcoveridx : projCoverIndex n
      (projChartPointSection n (projConeIndex n x)
        (projConeRatios n x)) =
      projConeIndex n x := by
    refine finMinUnique _ _ _ ⟨?_, fun j hjcover => ?_⟩
    · show projPointImage n (projChartPointSection n (projConeIndex n x)
          (projConeRatios n x)) complexBasePoint ∈
          Proj.basicOpen (ProjectiveGrading n)
            (MvPolynomial.X (projConeIndex n x))
      refine (projChartMembershipIff n (projConeIndex n x)
        (projChartPointSection n (projConeIndex n x)
          (projConeRatios n x)) hpreS (projConeIndex n x)).mpr ?_
      rw [hread, projSectionCoords n x (projConeIndex n x),
        div_self hj₀ne]
      exact one_ne_zero
    · have hne : projChartReading n (projConeIndex n x)
          (projChartPointSection n (projConeIndex n x)
            (projConeRatios n x)) hpreS
          (projChartAssign n (projConeIndex n x) j) ≠ 0 :=
        (projChartMembershipIff n (projConeIndex n x)
          (projChartPointSection n (projConeIndex n x)
            (projConeRatios n x)) hpreS j).mp hjcover
      rw [hread] at hne
      rw [projSectionCoords n x j] at hne
      exact (projConeIndexSpec n x).2 j
        (fun hzero => hne (by rw [hzero, zero_div]))
  have hval : ∀ i, (projForwardCone n
      (projChartPointSection n (projConeIndex n x)
        (projConeRatios n x))).val i =
      x.val i / x.val (projConeIndex n x) := by
    intro i
    show projChartReading n (projCoverIndex n
        (projChartPointSection n (projConeIndex n x)
          (projConeRatios n x)))
      (projChartPointSection n (projConeIndex n x)
        (projConeRatios n x))
      (projHpre n
        (projChartPointSection n (projConeIndex n x)
          (projConeRatios n x)))
      (projChartAssign n (projCoverIndex n
        (projChartPointSection n (projConeIndex n x)
          (projConeRatios n x))) i) = _
    rw [projChartReadingAssignIndexCongr hcoveridx
      (projChartPointSection n (projConeIndex n x)
        (projConeRatios n x))
      (projHpre n
        (projChartPointSection n (projConeIndex n x)
          (projConeRatios n x))) hpreS i, hread]
    exact projSectionCoords n x i
  have hstep1 : projForward n (projGateSection n
      (Quotient.mk (projectiveConeSetoid n) x)) =
      Quotient.mk (projectiveConeSetoid n)
        (projForwardCone n
          (projChartPointSection n (projConeIndex n x)
            (projConeRatios n x))) := rfl
  rw [hstep1]
  refine Quotient.sound ⟨x.val (projConeIndex n x), hj₀ne, ?_⟩
  show x.val = (fun i : Fin (n + 1) =>
    x.val (projConeIndex n x) *
      (projForwardCone n
        (projChartPointSection n (projConeIndex n x)
          (projConeRatios n x))).val i)
  funext i
  rw [hval i]
  field_simp

/-! ## §13 THE GATE (G0-A's ambient base case, discharged) -/

/-- **THE AMBIENT PROJECTIVE POINTS GATE, CONSTRUCTED** — the classification
of `ℙ^n_ℂ`'s complex points as `ℂ*`-lines of the punctured cone, for every
ambient dimension at once: the explicit `Equiv.mk` with the forward map of
§9, the backward map of §10, and §12's two laws (the `quadricPointsGate`
twin, `GSTQuadricPointsGateDischarge.lean:1227-1231`).  This is
`ProjectivePointsGateData` — the ONE named residual of the GAGA strike
(`GSTG0GateDischargeGAGA.lean:261`), now a THEOREM-GRADE CONSTRUCTION. -/
noncomputable def theProjectivePointsGate :
    GSTG0GateDischargeGAGA.ProjectivePointsGateData where
  equiv n :=
    ⟨projForward n, projGateSection n,
      projGateSectionProjForward n,
      projForwardProjGateSection n⟩

/-- **THE POINTS CLASSIFICATION ITSELF** — every complex point of every
projective n-space IS a `ℂ*`-line of the punctured cone, canonically
(the gate's field, stated). -/
noncomputable def projectivePointsEquiv (n : Nat) :
    GSTG0GateDischargeGAGA.ProjectiveSpacePoint n ≃
      GSTG0GateDischargeGAGA.projectiveConeSpace n :=
  theProjectivePointsGate.equiv n

/-- **G0-A IS UNCONDITIONAL.**  Every smooth projective complex scheme
carries its honest analytification — the G0-A field of the nine-gate
ledger, with NO gate input: the named residual `ProjectivePointsGateData`
of the GAGA strike is discharged by §13's constructed gate, and the
composition
`g0A_analytification_of_projectivePointsGate`
(`GSTG0GateDischargeGAGA.lean:341-344`) is a plain definition.  The
nine-gate ledger of `GSTUniversalGenuineClosure.lean` shrinks by exactly
one field: G0-A is no longer an input. -/
noncomputable def g0A_analytification_unconditional
    (V : SmoothProjectiveComplexScheme) :
    AnalytificationData V :=
  g0A_analytification_of_projectivePointsGate theProjectivePointsGate V

/-- **THE ANALYTIFICATION IS THE GAGA PRODUCT** — field receipt: the
unconditional analytification IS §4 of the GAGA module at the constructed
gate (definitional). -/
theorem g0A_unconditional_eq_gagaProduct
    (V : SmoothProjectiveComplexScheme) :
    g0A_analytification_unconditional V =
      g0A_analytification_of_projectivePointsGate theProjectivePointsGate V :=
  rfl

end GSTProjectivePointsGate

/-! ## CI receipts (the kernel verdict is the arbiter) -/

#print axioms GSTProjectivePointsGate.theProjectivePointsGate
#print axioms GSTProjectivePointsGate.g0A_analytification_unconditional
#print axioms GSTProjectivePointsGate.projChartPointSectionOfSection
#print axioms GSTProjectivePointsGate.projGateSectionProjForward
#print axioms GSTProjectivePointsGate.projForwardProjGateSection
