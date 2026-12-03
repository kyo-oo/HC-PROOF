import Mathlib
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import GSTQuadricRing
import GSTQuadricWorldCarrier
import GSTQuadricWorld
import GSTFiniteLinePointAlgebra
import GSTCompactNativeCyclePresentation
import GSTClassicalHodgePointKernelOperatorLift
import GSTQuadricClassScaffold

/-
Copyright (c) 2026. The HC-PROOF campaign. All rights reserved.

# WAVE2-SEEDS — THE QUADRIC WORLD'S RULING SEED CYCLES

The two codimension-`m` seed cycles `Z_A Z_B` of the quadric world (the gates
`(Z_A Z_B : codimensionCycles (quadricWorld m).X m)` and
`(hZAB : LinearIndependent ℚ ![Z_A, Z_B])` of `quadric_world_hodge_closure`,
`GSTQuadricHodgeData.lean:979-982`), forged from the TWO RULINGS of the split
quadric `Q_{2m} = {Σ_{i ≤ m} X_i X_{2m+1-i} = 0}`: `L_A = {X_{m+1} = … =
X_{2m+1} = 0}` (side A keeps the head variables) and `L_B = {X_0 = … = X_m =
0}` (side B keeps the tail variables).

Each form term `X_i X_{2m+1-i}` (`i ≤ m`) has one factor in the head and one
in the tail, so the form dies when either side's complement is killed: the
side projection `quadSideProj` descends to the quadric quotient as the
RETRACTION `quadSideRetraction` (§2), its kernel is exactly the side ideal,
which is therefore prime (the `lineGenericIdeal_isPrime` route,
`GSTFiniteLinePointAlgebra.lean:413-428`) and yields Proj-points away from the
irrelevant ideal (the `lineGenericPoint` route, :737-755).

THE ONE ISOLATED HYPOTHESIS.  The coheight `Order.coheight (ruling point) = m`
(deliverable 3) is NOT proved here: its upper bound is a Krull-dimension
computation at the ruling and its lower bound needs the primality of the
intermediate quadric-cone ideals (e.g. irreducibility of the split form); no
green lattice fact of the corpus or of Mathlib gives either.  It is isolated as
the single explicit hypothesis `QuadricRulingLattice m` (§4), which the seeds
and their independence consume.  §1-§3 and the seed construction, nonvanishing
and independence are unconditional given that hypothesis.
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTQuadricRing GSTQuadricWorldCarrier GSTQuadricWorld
open GSTNativeCodimensionCyclePresentation GSTCompactNativeCyclePresentation
open GSTGeometricRealizationStage2D
open GSTClassicalHodgePointKernelOperatorLift
open MvPolynomial

namespace GSTQuadricSeeds

/-! ## §1 The side data: kept variables, the side projection, the side ideal -/

/-- **SIDE A** — the head variables `X₀, …, X_m` (the live coordinates of `L_A`). -/
def quadSideA (m : ℕ) (i : Fin (2 * m + 2)) : Prop :=
  (i : ℕ) < m + 1

/-- **SIDE B** — the tail variables `X_{m+1}, …, X_{2m+1}` (the live coordinates of `L_B`). -/
def quadSideB (m : ℕ) (i : Fin (2 * m + 2)) : Prop :=
  m < (i : ℕ)

instance (m : ℕ) : DecidablePred (quadSideA m) := fun _ => Nat.decLt _ _
instance (m : ℕ) : DecidablePred (quadSideB m) := fun _ => Nat.decLt _ _

/-- **THE SIDE FAMILY** — a kept variable maps to its own copy, a killed one to zero. -/
def quadSideFamily (m : ℕ) (S : Fin (2 * m + 2) → Prop) [DecidablePred S]
    (i : Fin (2 * m + 2)) :
    MvPolynomial {k : Fin (2 * m + 2) // S k} ℂ :=
  if h : S i then (X ⟨i, h⟩ : MvPolynomial {k : Fin (2 * m + 2) // S k} ℂ) else 0

/-- **THE SIDE PROJECTION** — the substitution killing every variable outside the side. -/
noncomputable def quadSideProj (m : ℕ) (S : Fin (2 * m + 2) → Prop) [DecidablePred S] :
    quadRing m →ₐ[ℂ] MvPolynomial {k : Fin (2 * m + 2) // S k} ℂ :=
  MvPolynomial.aeval (quadSideFamily m S)

/-- **THE SIDE INCLUSION** — the kept variables embed back into the quadric ring. -/
noncomputable def quadSideIncl (m : ℕ) (S : Fin (2 * m + 2) → Prop) :
    MvPolynomial {k : Fin (2 * m + 2) // S k} ℂ →ₐ[ℂ] quadRing m :=
  MvPolynomial.aeval (fun i : {k : Fin (2 * m + 2) // S k} =>
    (X (i : Fin (2 * m + 2)) : quadRing m))

/-- **THE KILLED-VARIABLE IDEAL** (ring level) — spanned by the variables outside the side. -/
def quadSideKilledIdealRing (m : ℕ) (S : Fin (2 * m + 2) → Prop) :
    Ideal (quadRing m) :=
  Ideal.span (Set.range fun j : {j : Fin (2 * m + 2) // ¬ S j} =>
    (X (j : Fin (2 * m + 2)) : quadRing m))

/-- **THE SIDE IDEAL** — spanned by the images in the quadric quotient of the killed
variables (the `lineGenericIdeal` twin, `GSTFiniteLinePointAlgebra.lean:326`). -/
def quadSideIdeal (m : ℕ) (S : Fin (2 * m + 2) → Prop) : Ideal (quadQuotient m) :=
  Ideal.span (Set.range fun j : {j : Fin (2 * m + 2) // ¬ S j} =>
    quadQuotientMap m (X j.1))

/-- **THE ISOTROPY CONDITION** — no pair of variables matched by a term of the split
form (`X_i` with `X_{2m+1-i}`, `i ≤ m`) lies entirely inside the side. -/
def QuadSideIsotropic (m : ℕ) (S : Fin (2 * m + 2) → Prop) : Prop :=
  ∀ i : Fin (m + 1),
    ¬ (S (i.castLE (by omega : m + 1 ≤ 2 * m + 2)) ∧
      S (Fin.mk (2 * m + 1 - (i : ℕ)) (by omega : 2 * m + 1 - (i : ℕ) < 2 * m + 2)))

theorem mem_quadSideKilledIdealRing (m : ℕ) (S : Fin (2 * m + 2) → Prop)
    {a : Fin (2 * m + 2)} (ha : ¬ S a) :
    (X a : quadRing m) ∈ quadSideKilledIdealRing m S :=
  Ideal.subset_span ⟨⟨a, ha⟩, rfl⟩

/-- A killed variable's image lies in the side ideal (the `mem_lineGenericIdeal`
twin, `GSTFiniteLinePointAlgebra.lean:330-333`). -/
theorem mem_quadSideIdeal (m : ℕ) (S : Fin (2 * m + 2) → Prop) {a : Fin (2 * m + 2)}
    (ha : ¬ S a) : quadQuotientMap m (X a) ∈ quadSideIdeal m S :=
  Ideal.subset_span ⟨⟨a, ha⟩, rfl⟩

theorem quadSideProj_X (m : ℕ) (S : Fin (2 * m + 2) → Prop) [DecidablePred S]
    (a : Fin (2 * m + 2)) :
    quadSideProj m S (X a) =
      if h : S a then (X ⟨a, h⟩ : MvPolynomial {k : Fin (2 * m + 2) // S k} ℂ) else 0 := by
  simp only [quadSideProj, quadSideFamily, MvPolynomial.aeval_X]

theorem quadSideIncl_X (m : ℕ) (S : Fin (2 * m + 2) → Prop)
    (i : {k : Fin (2 * m + 2) // S k}) :
    quadSideIncl m S (X i) = (X (i : Fin (2 * m + 2)) : quadRing m) := by
  simp only [quadSideIncl, MvPolynomial.aeval_X]

/-- A form term with a killed factor projects to zero. -/
theorem quadSideProj_pair (m : ℕ) (S : Fin (2 * m + 2) → Prop) [DecidablePred S]
    {a b : Fin (2 * m + 2)} (hab : ¬ (S a ∧ S b)) :
    quadSideProj m S ((X a : quadRing m) * X b) = 0 := by
  rw [map_mul, quadSideProj_X, quadSideProj_X]
  by_cases ha : S a
  · rw [dif_pos ha, dif_neg (fun hb => hab ⟨ha, hb⟩), mul_zero]
  · rw [dif_neg ha, zero_mul]

/-- **THE FORM DIES UNDER THE SIDE PROJECTION.** -/
theorem quadSideProj_quadricForm (m : ℕ) (S : Fin (2 * m + 2) → Prop) [DecidablePred S]
    (hiso : QuadSideIsotropic m S) : quadSideProj m S (quadricForm m) = 0 := by
  unfold quadricForm
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact quadSideProj_pair m S (hiso i)

/-- **THE ROUND TRIP** — projection after inclusion is the identity. -/
theorem quadSideProj_comp_quadSideIncl (m : ℕ) (S : Fin (2 * m + 2) → Prop)
    [DecidablePred S] :
    (quadSideProj m S).comp (quadSideIncl m S) =
      AlgHom.id ℂ (MvPolynomial {k : Fin (2 * m + 2) // S k} ℂ) := by
  refine MvPolynomial.algHom_ext fun a => ?_
  simp only [AlgHom.comp_apply, quadSideIncl_X, quadSideProj_X, dif_pos a.2,
    AlgHom.id_apply]

/-! ## §2 The retraction and the primality of the side ideal -/

/-- Every quadric polynomial is congruent to its (included) side projection modulo the
killed-variable ideal (the `sub_projector_mem` twin). -/
theorem sub_quadSideProj_mem (m : ℕ) (S : Fin (2 * m + 2) → Prop) [DecidablePred S]
    (q : quadRing m) :
    q - quadSideIncl m S (quadSideProj m S q) ∈ quadSideKilledIdealRing m S := by
  have hagree : (Ideal.Quotient.mkₐ ℂ (quadSideKilledIdealRing m S)).comp
      ((quadSideIncl m S).comp (quadSideProj m S)) =
      (Ideal.Quotient.mkₐ ℂ (quadSideKilledIdealRing m S)) := by
    refine MvPolynomial.algHom_ext fun a => ?_
    have hgen : (X a : quadRing m) - quadSideIncl m S (quadSideProj m S (X a)) ∈
        quadSideKilledIdealRing m S := by
      by_cases ha : S a
      · have hround : quadSideIncl m S (quadSideProj m S (X a)) = (X a : quadRing m) := by
          simp only [quadSideProj_X, dif_pos ha, quadSideIncl_X]
        rw [hround, sub_self]
        exact Submodule.zero_mem _
      · simp only [quadSideProj_X, dif_neg ha, map_zero, sub_zero]
        exact mem_quadSideKilledIdealRing m S ha
    exact ((Ideal.Quotient.eq (I := quadSideKilledIdealRing m S)).mpr hgen).symm
  have happ := DFunLike.congr_fun hagree q
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at happ
  have hz : (Ideal.Quotient.mkₐ ℂ (quadSideKilledIdealRing m S)) (q -
      quadSideIncl m S (quadSideProj m S q)) = 0 := by
    rw [map_sub, ← happ, sub_self]
  rw [← map_zero (Ideal.Quotient.mkₐ ℂ (quadSideKilledIdealRing m S))] at hz
  have hmem := (Ideal.Quotient.eq (I := quadSideKilledIdealRing m S)).mp hz
  rwa [sub_zero] at hmem

/-- **THE KERNEL LAW** — the kernel of the side projection is exactly the killed-variable
ideal (the `ker_blockProjAt` twin). -/
theorem ker_quadSideProj (m : ℕ) (S : Fin (2 * m + 2) → Prop) [DecidablePred S] :
    RingHom.ker (quadSideProj m S).toRingHom = quadSideKilledIdealRing m S := by
  apply le_antisymm
  · intro t ht
    rw [RingHom.mem_ker] at ht
    have hz : quadSideIncl m S (quadSideProj m S t) = 0 := by
      have ht' : quadSideProj m S t = 0 := ht
      rw [ht', map_zero]
    have hmem := sub_quadSideProj_mem m S t
    rw [hz, sub_zero] at hmem
    exact hmem
  · rw [quadSideKilledIdealRing, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    show (X (j : Fin (2 * m + 2)) : quadRing m) ∈
      RingHom.ker (quadSideProj m S).toRingHom
    rw [RingHom.mem_ker]
    show quadSideProj m S (X (j : Fin (2 * m + 2))) = 0
    rw [quadSideProj_X, dif_neg j.2]

/-- **THE FORM LIES IN THE KERNEL** — the quadric ideal is killed by the side projection. -/
theorem quadIdeal_le_ker_quadSideProj (m : ℕ) (S : Fin (2 * m + 2) → Prop)
    [DecidablePred S] (hiso : QuadSideIsotropic m S) :
    quadIdeal m ≤ RingHom.ker (quadSideProj m S).toRingHom := by
  rw [quadIdeal, Ideal.span_le]
  rintro p hp
  unfold quadFormSet at hp
  rw [Set.mem_singleton_iff] at hp
  subst hp
  show quadricForm m ∈ RingHom.ker (quadSideProj m S).toRingHom
  rw [RingHom.mem_ker]
  show quadSideProj m S (quadricForm m) = 0
  exact quadSideProj_quadricForm m S hiso

/-- **THE SIDE RETRACTION** — the side projection descended to the quadric quotient (the
`blockProjQuotAt` twin, `GSTFiniteLinePointAlgebra.lean:350-356`). -/
noncomputable def quadSideRetraction (m : ℕ) (S : Fin (2 * m + 2) → Prop)
    [DecidablePred S] (hiso : QuadSideIsotropic m S) :
    quadQuotient m →ₐ[ℂ] MvPolynomial {k : Fin (2 * m + 2) // S k} ℂ :=
  Ideal.Quotient.liftₐ (quadIdeal m) (quadSideProj m S)
    (fun p hp => by
      have hk : p ∈ RingHom.ker (quadSideProj m S).toRingHom :=
        quadIdeal_le_ker_quadSideProj m S hiso hp
      rwa [RingHom.mem_ker] at hk)

theorem quadSideRetraction_mk (m : ℕ) (S : Fin (2 * m + 2) → Prop) [DecidablePred S]
    (hiso : QuadSideIsotropic m S) (t : quadRing m) :
    quadSideRetraction m S hiso (quadQuotientMap m t) = quadSideProj m S t := rfl

/-- **THE KERNEL CHARACTERIZATION AT THE SIDE IDEAL** — membership in the side ideal IS
vanishing under the retraction (the `mem_lineGenericIdeal_iff` twin, :379-410). -/
theorem mem_quadSideIdeal_iff (m : ℕ) (S : Fin (2 * m + 2) → Prop) [DecidablePred S]
    (hiso : QuadSideIsotropic m S) (y : quadQuotient m) :
    y ∈ quadSideIdeal m S ↔ quadSideRetraction m S hiso y = 0 := by
  obtain ⟨t, rfl⟩ := quadQuotientMap_surjective m y
  constructor
  · intro hy
    have hle : quadSideIdeal m S ≤
        RingHom.ker (quadSideRetraction m S hiso).toRingHom := by
      rw [quadSideIdeal, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      show quadQuotientMap m (X (j : Fin (2 * m + 2))) ∈
        RingHom.ker (quadSideRetraction m S hiso).toRingHom
      rw [RingHom.mem_ker]
      show quadSideRetraction m S hiso (quadQuotientMap m (X (j : Fin (2 * m + 2)))) = 0
      rw [quadSideRetraction_mk, quadSideProj_X, dif_neg j.2]
    have hk := hle hy
    rwa [RingHom.mem_ker] at hk
  · intro hy
    rw [quadSideRetraction_mk] at hy
    have hker : t ∈ RingHom.ker (quadSideProj m S).toRingHom := by
      rw [RingHom.mem_ker]
      exact hy
    have htail : t ∈ quadSideKilledIdealRing m S := by
      rw [ker_quadSideProj] at hker
      exact hker
    have hmap : quadQuotientMap m t ∈
        Ideal.map (quadQuotientMap m).toRingHom (quadSideKilledIdealRing m S) :=
      Ideal.mem_map_of_mem _ htail
    rw [quadSideKilledIdealRing, Ideal.map_span, ← Set.range_comp] at hmap
    simp only [Function.comp_def] at hmap
    exact hmap

/-- **THE SIDE IDEAL IS PRIME** (the `lineGenericIdeal_isPrime` twin, :413-428): the
retraction lands in the polynomial ring on the kept variables, an integral domain. -/
theorem quadSideIdeal_isPrime (m : ℕ) (S : Fin (2 * m + 2) → Prop) [DecidablePred S]
    (hiso : QuadSideIsotropic m S) :
    (quadSideIdeal m S).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : quadQuotient m) ∈ quadSideIdeal m S := by
      rw [htop]; trivial
    have hz := (mem_quadSideIdeal_iff m S hiso 1).mp h1
    rw [map_one] at hz
    exact one_ne_zero hz
  · intro x y hxy
    have hx : quadSideRetraction m S hiso (x * y) = 0 :=
      (mem_quadSideIdeal_iff m S hiso _).mp hxy
    rw [map_mul, mul_eq_zero] at hx
    rcases hx with h | h
    · exact Or.inl ((mem_quadSideIdeal_iff m S hiso _).mpr h)
    · exact Or.inr ((mem_quadSideIdeal_iff m S hiso _).mpr h)

/-- **A KEPT VARIABLE DOES NOT VANISH ON THE SIDE** (the `lineQuotientMap_X_pair_not_mem`
twin, :430-435). -/
theorem quadQuotientMap_X_not_mem_quadSideIdeal (m : ℕ) (S : Fin (2 * m + 2) → Prop)
    [DecidablePred S] (hiso : QuadSideIsotropic m S) {a : Fin (2 * m + 2)} (ha : S a) :
    quadQuotientMap m (X a) ∉ quadSideIdeal m S := by
  intro hmem
  have hz := (mem_quadSideIdeal_iff m S hiso _).mp hmem
  rw [quadSideRetraction_mk, quadSideProj_X, dif_pos ha] at hz
  exact X_ne_zero (s := (⟨a, ha⟩ : {k : Fin (2 * m + 2) // S k})) hz

/-! ## §3 The homogeneous side ideal and the two ruling points -/

/-- **THE VARIABLE IMAGES ARE OF DEGREE ONE** (the `lineQuotientMap_X_mem_lineGrading_one`
twin, `GSTFiniteLinePointAlgebra.lean:696-699`). -/
theorem quadQuotientMap_X_mem_quadGrading_one (m : ℕ) (a : Fin (2 * m + 2)) :
    quadQuotientMap m (X a) ∈ quadGrading m 1 :=
  quadQuotientMap_mem_quadGrading m 1 (X a)
    ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X ℂ a))

/-- **THE SIDE HOMOGENEOUS IDEAL** — the side ideal as a `HomogeneousIdeal` of the
quotient grading (the `lineGenericHomogeneousIdeal` twin, :704-715). -/
noncomputable def quadSideHomogeneousIdeal (m : ℕ) (S : Fin (2 * m + 2) → Prop) :
    HomogeneousIdeal (quadGrading m) where
  toSubmodule := quadSideIdeal m S
  is_homogeneous' := by
    rw [quadSideIdeal]
    exact Ideal.homogeneous_span (𝒜 := quadGrading m)
      (Set.range fun j : {j : Fin (2 * m + 2) // ¬ S j} =>
        quadQuotientMap m (X j.1))
      (by
        rintro p ⟨j, hj, rfl⟩
        exact ⟨1, quadQuotientMap_X_mem_quadGrading_one m j.1⟩)

theorem quadSideHomogeneousIdeal_toIdeal (m : ℕ) (S : Fin (2 * m + 2) → Prop) :
    (quadSideHomogeneousIdeal m S).toIdeal = quadSideIdeal m S := rfl

/-- **THE SIDE POINT** — the Proj-point of the side homogeneous ideal (the
`lineGenericPoint` twin, :737-755). -/
noncomputable def quadSidePoint (m : ℕ) (S : Fin (2 * m + 2) → Prop) [DecidablePred S]
    (hiso : QuadSideIsotropic m S) (a : Fin (2 * m + 2)) (ha : S a) :
    quadricScheme m where
  asHomogeneousIdeal := quadSideHomogeneousIdeal m S
  isPrime := quadSideIdeal_isPrime m S hiso
  not_irrelevant_le := by
    intro hle
    have hmem : quadQuotientMap m (X a) ∈ quadSideIdeal m S := by
      have h1 : quadQuotientMap m (X a) ∈
          (HomogeneousIdeal.irrelevant (quadGrading m)).toIdeal :=
        HomogeneousIdeal.mem_irrelevant_of_mem (quadGrading m) (by omega)
          (quadQuotientMap_X_mem_quadGrading_one m a)
      have h2 : (HomogeneousIdeal.irrelevant (quadGrading m)).toIdeal ≤
          quadSideIdeal m S := by
        show (HomogeneousIdeal.irrelevant (quadGrading m)).toIdeal ≤
          (quadSideHomogeneousIdeal m S).toIdeal
        exact (toIdeal_le_toIdeal_iff).mpr hle
      exact h2 h1
    exact quadQuotientMap_X_not_mem_quadSideIdeal m S hiso ha hmem

/-- The side point's homogeneous ideal IS the side ideal (the `lineGenericPoint_asIdeal` twin). -/
theorem quadSidePoint_asIdeal (m : ℕ) (S : Fin (2 * m + 2) → Prop) [DecidablePred S]
    (hiso : QuadSideIsotropic m S) (a : Fin (2 * m + 2)) (ha : S a) :
    (quadSidePoint m S hiso a ha).asHomogeneousIdeal.toIdeal = quadSideIdeal m S := rfl

/-- Both sides are isotropic for the split form. -/
theorem quadSideA_isotropic (m : ℕ) : QuadSideIsotropic m (quadSideA m) := by
  intro i ⟨_, h2⟩
  change (2 * m + 1 - (i : ℕ) : ℕ) < m + 1 at h2
  omega

theorem quadSideB_isotropic (m : ℕ) : QuadSideIsotropic m (quadSideB m) := by
  intro i ⟨h1, _⟩
  change m < (i : ℕ) at h1
  omega

/-- **THE RULING IDEAL A** — the images of the tail variables `X_{m+1}, …, X_{2m+1}`
(the prime of `L_A`'s generic point). -/
abbrev quadricRulingIdealA (m : ℕ) : Ideal (quadQuotient m) :=
  quadSideIdeal m (quadSideA m)

/-- **THE RULING IDEAL B** — the images of the head variables `X_0, …, X_m`
(the prime of `L_B`'s generic point). -/
abbrev quadricRulingIdealB (m : ℕ) : Ideal (quadQuotient m) :=
  quadSideIdeal m (quadSideB m)

theorem mem_quadricRulingIdealA (m : ℕ) {a : Fin (2 * m + 2)} (ha : m + 1 ≤ (a : ℕ)) :
    quadQuotientMap m (X a) ∈ quadricRulingIdealA m :=
  mem_quadSideIdeal m (quadSideA m) (Nat.not_lt.mpr ha)

theorem mem_quadricRulingIdealB (m : ℕ) {a : Fin (2 * m + 2)} (ha : (a : ℕ) ≤ m) :
    quadQuotientMap m (X a) ∈ quadricRulingIdealB m :=
  mem_quadSideIdeal m (quadSideB m) (fun h => absurd h (Nat.not_lt.mpr ha))

theorem quadQuotientMap_X_not_mem_quadricRulingIdealA (m : ℕ) {a : Fin (2 * m + 2)}
    (ha : (a : ℕ) < m + 1) : quadQuotientMap m (X a) ∉ quadricRulingIdealA m :=
  quadQuotientMap_X_not_mem_quadSideIdeal m (quadSideA m) (quadSideA_isotropic m) ha

theorem quadQuotientMap_X_not_mem_quadricRulingIdealB (m : ℕ) {a : Fin (2 * m + 2)}
    (ha : m < (a : ℕ)) : quadQuotientMap m (X a) ∉ quadricRulingIdealB m :=
  quadQuotientMap_X_not_mem_quadSideIdeal m (quadSideB m) (quadSideB_isotropic m) ha

/-- **THE RULING IDEALS ARE PRIME**; they are homogeneous (the homogeneous ideals of the
ruling points below). -/
theorem quadricRulingIdealA_isPrime (m : ℕ) : (quadricRulingIdealA m).IsPrime :=
  quadSideIdeal_isPrime m (quadSideA m) (quadSideA_isotropic m)

theorem quadricRulingIdealB_isPrime (m : ℕ) : (quadricRulingIdealB m).IsPrime :=
  quadSideIdeal_isPrime m (quadSideB m) (quadSideB_isotropic m)

/-- **THE RULING POINT A** — the generic point of the ruling `L_A` (`X_{m+1} = … = X_{2m+1} = 0`). -/
noncomputable def quadricRulingPointA (m : ℕ) : quadricScheme m :=
  quadSidePoint m (quadSideA m) (quadSideA_isotropic m) ⟨0, by omega⟩
    (Nat.succ_pos m : quadSideA m ⟨0, by omega⟩)

/-- **THE RULING POINT B** — the generic point of the ruling `L_B` (`X_0 = … = X_m = 0`). -/
noncomputable def quadricRulingPointB (m : ℕ) : quadricScheme m :=
  quadSidePoint m (quadSideB m) (quadSideB_isotropic m) ⟨m + 1, by omega⟩
    (Nat.lt_succ_self m : quadSideB m ⟨m + 1, by omega⟩)

theorem quadricRulingPointA_asIdeal (m : ℕ) :
    (quadricRulingPointA m).asHomogeneousIdeal.toIdeal = quadricRulingIdealA m := rfl

theorem quadricRulingPointB_asIdeal (m : ℕ) :
    (quadricRulingPointB m).asHomogeneousIdeal.toIdeal = quadricRulingIdealB m := rfl

/-- The ruling points do not contain the irrelevant ideal. -/
theorem quadricRulingPointA_not_irrelevant_le (m : ℕ) :
    ¬ (HomogeneousIdeal.irrelevant (quadGrading m)) ≤
      (quadricRulingPointA m).asHomogeneousIdeal :=
  (quadricRulingPointA m).not_irrelevant_le

theorem quadricRulingPointB_not_irrelevant_le (m : ℕ) :
    ¬ (HomogeneousIdeal.irrelevant (quadGrading m)) ≤
      (quadricRulingPointB m).asHomogeneousIdeal :=
  (quadricRulingPointB m).not_irrelevant_le

/-- **THE TWO RULINGS ARE DISTINCT** — `X₀` vanishes on `L_B` but not on `L_A`. -/
theorem quadricRulingPointA_ne_quadricRulingPointB (m : ℕ) :
    quadricRulingPointA m ≠ quadricRulingPointB m := by
  intro h
  have hideal : (quadricRulingPointA m).asHomogeneousIdeal.toIdeal =
      (quadricRulingPointB m).asHomogeneousIdeal.toIdeal := by rw [h]
  have hmem : quadQuotientMap m (X (⟨0, by omega⟩ : Fin (2 * m + 2))) ∈
      quadricRulingIdealA m := by
    rw [← quadricRulingPointA_asIdeal, hideal, quadricRulingPointB_asIdeal]
    exact mem_quadricRulingIdealB m (Nat.zero_le m)
  exact quadQuotientMap_X_not_mem_quadricRulingIdealA m (Nat.succ_pos _) hmem

/-! ## §4 The ruling lattice hypothesis, the seed cycles, their independence -/

attribute [local instance] specializationOrder

/-- **THE RULING LATTICE HYPOTHESIS** (the single isolated gate of this module, in the
specialization order on the quadric scheme): the generic point of each ruling has
codimension `m` — the two coheight identities of deliverable 3. -/
def QuadricRulingLattice (m : ℕ) : Prop :=
  Order.coheight (quadricRulingPointA m) = m ∧
    Order.coheight (quadricRulingPointB m) = m

/-- The ruling points as genuine codimension-`m` points. -/
noncomputable def quadricRulingCodimPointA (m : ℕ) (h : QuadricRulingLattice m) :
    CodimensionPoint (quadricScheme m) m :=
  ⟨quadricRulingPointA m, h.1⟩

noncomputable def quadricRulingCodimPointB (m : ℕ) (h : QuadricRulingLattice m) :
    CodimensionPoint (quadricScheme m) m :=
  ⟨quadricRulingPointB m, h.2⟩

/-- **THE RULING SEED A** — the unit cycle at the generic point of `L_A`. -/
noncomputable def quadricRulingSeedA (m : ℕ) (h : QuadricRulingLattice m) :
    codimensionCycles (quadricWorld m).X m :=
  codimensionPointCycle (quadricWorld m).X m ⟨quadricRulingPointA m, h.1⟩

/-- **THE RULING SEED B** — the unit cycle at the generic point of `L_B`. -/
noncomputable def quadricRulingSeedB (m : ℕ) (h : QuadricRulingLattice m) :
    codimensionCycles (quadricWorld m).X m :=
  codimensionPointCycle (quadricWorld m).X m ⟨quadricRulingPointB m, h.2⟩

/-- **THE SEEDS DO NOT VANISH** (the `codimensionPointCycle_ne_zero` receipt,
`GSTFiniteLinePointAlgebra.lean:1401-1408`). -/
theorem quadricRulingSeedA_ne_zero (m : ℕ) (h : QuadricRulingLattice m) :
    quadricRulingSeedA m h ≠ 0 :=
  GSTFiniteLinePointAlgebra.codimensionPointCycle_ne_zero
    (⟨quadricRulingPointA m, h.1⟩ : CodimensionPoint (quadricWorld m).X m)

theorem quadricRulingSeedB_ne_zero (m : ℕ) (h : QuadricRulingLattice m) :
    quadricRulingSeedB m h ≠ 0 :=
  GSTFiniteLinePointAlgebra.codimensionPointCycle_ne_zero
    (⟨quadricRulingPointB m, h.2⟩ : CodimensionPoint (quadricWorld m).X m)

/-- **THE RULING SEEDS ARE INDEPENDENT.**  The atom-separation route of the honest data
(`honestCycleClassZero_atom`, `GSTFiniteLineHonestHodgeData.lean:124-140`, through
`presentationOfNativeCycle_point`, `GSTCompactNativeCyclePresentation.lean:61-78`): the
presentation of each unit point-cycle is the single term at its own point, and the two
points are distinct, so the coefficient at `L_A`'s point forces `c 0 = 0` and the
nonvanishing of the seed B forces `c 1 = 0` (the pair-reading pattern of
`independent_of_pair_readings`, `GSTQuadricClassScaffold.lean:289`). -/
theorem quadricRulingSeeds_independent (m : ℕ) [NeZero m] (h : QuadricRulingLattice m) :
    LinearIndependent ℚ ![quadricRulingSeedA m h, quadricRulingSeedB m h] := by
  letI : CompactSpace (quadricWorld m).X := smoothProjectiveCompactSpace (quadricWorld m)
  have hcompA : presentationOfNativeCycleLinear (quadricWorld m).X m (quadricRulingSeedA m h) =
      Finsupp.single (⟨quadricRulingPointA m, h.1⟩ : CodimensionPoint (quadricWorld m).X m) 1 := by
    rw [presentationOfNativeCycleLinear_apply]
    exact presentationOfNativeCycle_point (quadricWorld m).X m
      ⟨quadricRulingPointA m, h.1⟩
  have hcompB : presentationOfNativeCycleLinear (quadricWorld m).X m (quadricRulingSeedB m h) =
      Finsupp.single (⟨quadricRulingPointB m, h.2⟩ : CodimensionPoint (quadricWorld m).X m) 1 := by
    rw [presentationOfNativeCycleLinear_apply]
    exact presentationOfNativeCycle_point (quadricWorld m).X m
      ⟨quadricRulingPointB m, h.2⟩
  have hne : (⟨quadricRulingPointA m, h.1⟩ : CodimensionPoint (quadricWorld m).X m) ≠
      ⟨quadricRulingPointB m, h.2⟩ := by
    intro heq
    simp only [CodimensionPoint, Subtype.mk.injEq] at heq
    exact quadricRulingPointA_ne_quadricRulingPointB m heq
  refine GSTQuadricClassScaffold.independent_of_pair_readings
    ((Finsupp.lapply (quadricRulingCodimPointA m h)).comp
      (presentationOfNativeCycleLinear (quadricWorld m).X m))
    ((Finsupp.lapply (quadricRulingCodimPointB m h)).comp
      (presentationOfNativeCycleLinear (quadricWorld m).X m)) ?_ ?_ ?_
  · show presentationOfNativeCycleLinear (quadricWorld m).X m (quadricRulingSeedA m h)
        (⟨quadricRulingPointA m, h.1⟩ : CodimensionPoint (quadricWorld m).X m) ≠ 0
    rw [hcompA, Finsupp.single_eq_same]
    exact one_ne_zero
  · show presentationOfNativeCycleLinear (quadricWorld m).X m (quadricRulingSeedB m h)
        (⟨quadricRulingPointA m, h.1⟩ : CodimensionPoint (quadricWorld m).X m) = 0
    rw [hcompB, Finsupp.single_eq_of_ne hne]
  · show presentationOfNativeCycleLinear (quadricWorld m).X m (quadricRulingSeedB m h)
        (⟨quadricRulingPointB m, h.2⟩ : CodimensionPoint (quadricWorld m).X m) ≠ 0
    rw [hcompB, Finsupp.single_eq_same]
    exact one_ne_zero

end GSTQuadricSeeds

end -- noncomputable section
