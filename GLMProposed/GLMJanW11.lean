/-
GLM-PROPOSED, unchecked (January closure, Wave 1, worker 1).  Never compiled in this audit.
No sorry/admit/native_decide/new axioms.  Imports only the pinned owner modules
`GSTNativeCenteredPatchBirth` (hence `GSTNativeMarkedFiniteJet`, `GSTNativeMarkedFirstJet`) and
`GSTNativeActualPrimeBank`, all present at integration head, plus Mathlib v4.33.0-rc2.

Subject: the two incoming patch families of `GSTNativeCenteredPatchBirth.sectionAt`
on a COMMON CARRIER RING, with pairwise-coprime marks.

The pinned `GSTNativeCenteredPatchBirth.exact_interaction` asks for three evaluations
`ev : Fin 3 → R →+* K` with ONE common section `c : K →+* R` (`hc : ∀ i x, ev i (c x) = x`) and
separating values.  On an honest original X over K this forces the three marks to be K-rational
points of one affine chart.  Here the carrier is instead a commutative ring `R` with three
pairwise-coprime ideals `M 0, M 1, M 2` (the chart primes of three marks).  Everything the
pinned theorems conclude is recovered (GLMJanW11.exact_interaction_via_coprime), and the
coprimality is shown to be NECESSARY (GLMJanW11.marks_coprime_of_jets): the pinned marks
f = (1,0,1), g = (0,1,1) cannot exist to any positive order at two marks that possess a common
specialisation in the carrier.  That is the exact blocking definition for grade-p marks on a
general smooth projective X; it is not discharged here.

Contents.
* `separators_of_coprime`       : separators from pairwise coprimality (no evaluations, no `c`).
* `coprime_marks_jets`          : f = (1,0,1), g = (0,1,1) modulo `(M i)^m`, six exact memberships.
* `coprime_marks_exact_interaction`, `coprime_marks_sevenReturn_jets` : the owner's two
  conclusions for coprime marks.
* `eval_kernels_coprime`, `exact_interaction_via_coprime` : the pinned evaluation carrier is a
  special case.
* `marks_coprime_of_jets`, `coprime_of_jet_contrast` : necessity (obstruction).
* `coprime_of_distinct_maximal` : closed points of any affine chart always qualify.
* `sectionAt_left/right/decompose`, `left_jet_independent_of_b`, `right_jet_independent_of_a`,
  `interior_interaction`, `sectionAt_congr` : the two incoming families, their independence,
  the exact mixed interaction, and coherence in the chosen jets.
* `sectionAt_map`, `centered_map`, `sevenReturn_map`, `coprime_marks_interaction_map`,
  `jets_transport`, `transported_interaction` : exact patch-to-section equations (naturality
  under ring homomorphisms, including localisations and the chart map).
* `original_chart_exact_interaction`: the common original carrier `Γ(X, embeddedU X e axis)`
  of the honest scheme X; the only geometric input is pairwise coprimality of the chart primes.
-/
import GSTNativeCenteredPatchBirth
import GSTNativeActualPrimeBank

noncomputable section

namespace GLMJanW11

open GSTNativeCenteredPatchBirth GSTNativeMarkedFiniteJet

section Carrier

variable {R : Type*} [CommRing R]

/-- Separators for three pairwise-coprime marks.  This replaces
`GSTNativeMarkedFirstJet.normalized_separators`, which needs evaluations into a common field
with a common section. -/
theorem separators_of_coprime (M : Fin 3 → Ideal R)
    (hcop : ∀ i j, i ≠ j → IsCoprime (M i) (M j)) :
    ∃ u : Fin 3 → R, (∀ i, u i - 1 ∈ M i) ∧ (∀ i j, i ≠ j → u i ∈ M j) := by
  classical
  have hex : ∀ i j, ∃ s : R, i ≠ j → (s ∈ M j ∧ 1 - s ∈ M i) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨0, fun h => absurd hij h⟩
    · obtain ⟨p, hp, q, hq, hpq⟩ := (hcop i j hij).exists
      refine ⟨q, fun _ => ⟨hq, ?_⟩⟩
      have h1 : 1 - q = p := by rw [← hpq]; ring
      rw [h1]
      exact hp
  choose q hq using hex
  refine ⟨fun i => ∏ j ∈ Finset.univ.erase i, q i j, ?_, ?_⟩
  · intro i
    dsimp only
    have h1 : Ideal.Quotient.mk (M i) (∏ j ∈ Finset.univ.erase i, q i j) = 1 := by
      rw [map_prod]
      apply Finset.prod_eq_one
      intro j hj
      have hij : j ≠ i := (Finset.mem_erase.mp hj).1
      have h0 : Ideal.Quotient.mk (M i) (1 - q i j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (hq i j (Ne.symm hij)).2
      have hs : q i j = 1 - (1 - q i j) := by ring
      rw [hs, map_sub, map_one, h0, sub_zero]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_one, h1, sub_self]
  · intro i j hij
    exact Ideal.prod_mem (M j) (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
      (hq i j hij).1

/-- The pinned marks f = (1,0,1), g = (0,1,1) at L = M 0, R = M 1, C = M 2, modulo the exact
powers `(M i)^m`, on any commutative ring with pairwise-coprime marks. -/
theorem coprime_marks_jets (M : Fin 3 → Ideal R)
    (hcop : ∀ i j, i ≠ j → IsCoprime (M i) (M j)) (m : ℕ) :
    ∃ f g : R, f - 1 ∈ (M 0) ^ m ∧ f ∈ (M 1) ^ m ∧ f - 1 ∈ (M 2) ^ m ∧
      g ∈ (M 0) ^ m ∧ g - 1 ∈ (M 1) ^ m ∧ g - 1 ∈ (M 2) ^ m := by
  classical
  obtain ⟨u, hu, hcross⟩ := separators_of_coprime M hcop
  obtain ⟨f, hf⟩ := exact_jets M m u (fun i => if i = 1 then 0 else 1) hu hcross
  obtain ⟨g, hg⟩ := exact_jets M m u (fun i => if i = 0 then 0 else 1) hu hcross
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hf 0
  · simpa using hf 1
  · simpa using hf 2
  · simpa using hg 0
  · simpa using hg 1
  · simpa using hg 2

/-- `GSTNativeCenteredPatchBirth.exact_interaction` for coprime marks: the a-jet at L, the b-jet
at R and the interacting interior ticket `H + a + b + a * b` at C. -/
theorem coprime_marks_exact_interaction (M : Fin 3 → Ideal R)
    (hcop : ∀ i j, i ≠ j → IsCoprime (M i) (M j)) (m : ℕ) :
    ∃ f g : R, ∀ H a b : R,
      sectionAt H f g a b - (H + a) ∈ (M 0) ^ m ∧
      sectionAt H f g a b - (H + b) ∈ (M 1) ^ m ∧
      sectionAt H f g a b - (H + a + b + a * b) ∈ (M 2) ^ m := by
  obtain ⟨f, g, hf0, hf1, hf2, hg0, hg1, hg2⟩ := coprime_marks_jets M hcop m
  exact ⟨f, g, fun H a b => ⟨incoming_left (M 0) m H f g a b hf0 hg0,
    incoming_right (M 1) m H f g a b hf1 hg1, interior (M 2) m H f g a b hf2 hg2⟩⟩

/-- `GSTNativeCenteredPatchBirth.sevenReturn_jets` for coprime marks. -/
theorem coprime_marks_sevenReturn_jets (M : Fin 3 → Ideal R)
    (hcop : ∀ i j, i ≠ j → IsCoprime (M i) (M j)) (m : ℕ) :
    ∃ f g : R, ∀ H : R,
      sevenReturn H f g ∈ (M 0) ^ m ∧
      sevenReturn H f g ∈ (M 1) ^ m ∧
      sevenReturn H f g - 14 ∈ (M 2) ^ m := by
  obtain ⟨f, g, hf0, hf1, hf2, hg0, hg1, hg2⟩ := coprime_marks_jets M hcop m
  refine ⟨f, g, fun H => ⟨?_, ?_, ?_⟩⟩
  · rw [sevenReturn_eq]
    exact ((M 0) ^ m).mul_mem_left _ hg0
  · rw [sevenReturn_eq, mul_assoc, mul_comm f g, ← mul_assoc]
    exact ((M 1) ^ m).mul_mem_left _ hf1
  · have hx : f * g - 1 ∈ (M 2) ^ m := by
      have he : f * g - 1 = (f - 1) * g + (g - 1) := by ring
      rw [he]
      exact ((M 2) ^ m).add_mem (((M 2) ^ m).mul_mem_right _ hf2) hg2
    rw [sevenReturn_eq, show (14 : R) * f * g - 14 = 14 * (f * g - 1) by ring]
    exact ((M 2) ^ m).mul_mem_left _ hx

section EvaluationCarrier

variable {K : Type*} [Field K]

/-- The kernels of the pinned evaluation carrier are pairwise coprime. -/
theorem eval_kernels_coprime (ev : Fin 3 → R →+* K) (c : K →+* R)
    (hc : ∀ i x, ev i (c x) = x) (hsep : ∀ i j, i ≠ j → ∃ v : R, ev i v ≠ ev j v) :
    ∀ i j, i ≠ j → IsCoprime (RingHom.ker (ev i)) (RingHom.ker (ev j)) := by
  intro i j hij
  obtain ⟨v, hv⟩ := hsep i j hij
  refine Ideal.isCoprime_iff_exists.mpr
    ⟨1 - (v - c (ev j v)) * c ((ev i v - ev j v)⁻¹), ?_,
      (v - c (ev j v)) * c ((ev i v - ev j v)⁻¹), ?_, by ring⟩
  · rw [RingHom.mem_ker, map_sub, map_one]
    have h1 : ev i ((v - c (ev j v)) * c ((ev i v - ev j v)⁻¹)) = 1 := by
      rw [map_mul, map_sub, hc, hc, mul_inv_cancel₀ (sub_ne_zero.mpr hv)]
    rw [h1, sub_self]
  · rw [RingHom.mem_ker, map_mul, map_sub, hc, sub_self, zero_mul]

/-- The owner's `exact_interaction` conclusion is the evaluation specialisation of
`coprime_marks_exact_interaction`. -/
theorem exact_interaction_via_coprime (ev : Fin 3 → R →+* K) (c : K →+* R)
    (hc : ∀ i x, ev i (c x) = x) (hsep : ∀ i j, i ≠ j → ∃ v : R, ev i v ≠ ev j v) (m : ℕ) :
    ∃ f g : R, ∀ H a b : R,
      sectionAt H f g a b - (H + a) ∈ (RingHom.ker (ev 0)) ^ m ∧
      sectionAt H f g a b - (H + b) ∈ (RingHom.ker (ev 1)) ^ m ∧
      sectionAt H f g a b - (H + a + b + a * b) ∈ (RingHom.ker (ev 2)) ^ m :=
  coprime_marks_exact_interaction _ (eval_kernels_coprime ev c hc hsep) m

end EvaluationCarrier

section Necessity

/-- A single contrast `f = 1 mod P`, `f = 0 mod Q` already forces `P` and `Q` coprime. -/
theorem coprime_of_jet_contrast {P Q : Ideal R} {f : R} (hf : f - 1 ∈ P) (hQ : f ∈ Q) :
    IsCoprime P Q :=
  Ideal.isCoprime_iff_exists.mpr
    ⟨1 - f, by rw [show (1 : R) - f = -(f - 1) by ring]; exact P.neg_mem hf, f, hQ, by ring⟩

theorem coprime_of_jet_contrast_pow {P Q : Ideal R} {m : ℕ} (hm : m ≠ 0) {f : R}
    (hf : f - 1 ∈ P ^ m) (hQ : f ∈ Q ^ m) : IsCoprime P Q :=
  have hP : P ^ m ≤ P := Ideal.pow_le_self hm
  have hQle : Q ^ m ≤ Q := Ideal.pow_le_self hm
  coprime_of_jet_contrast (hP hf) (hQle hQ)

/-- NECESSITY.  If the pinned marks exist to any positive order at `M 0, M 1, M 2`, then the
marks are pairwise coprime.  Hence at three grade-p branches of an honest X that meet inside the
carrier no such f, g exist. -/
theorem marks_coprime_of_jets (M : Fin 3 → Ideal R) {m : ℕ} (hm : m ≠ 0) (f g : R)
    (hf : f - 1 ∈ (M 0) ^ m ∧ f ∈ (M 1) ^ m ∧ f - 1 ∈ (M 2) ^ m)
    (hg : g ∈ (M 0) ^ m ∧ g - 1 ∈ (M 1) ^ m ∧ g - 1 ∈ (M 2) ^ m) :
    ∀ i j, i ≠ j → IsCoprime (M i) (M j) := by
  have h01 : IsCoprime (M 0) (M 1) := coprime_of_jet_contrast_pow hm hf.1 hf.2.1
  have h12 : IsCoprime (M 1) (M 2) :=
    (coprime_of_jet_contrast_pow hm hf.2.2 hf.2.1).symm
  have h02 : IsCoprime (M 0) (M 2) := (coprime_of_jet_contrast_pow hm hg.2.2 hg.1).symm
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact h01
    | exact h02
    | exact h12
    | exact h01.symm
    | exact h02.symm
    | exact h12.symm

/-- Closed points of an affine chart: distinct maximal ideals are always coprime. -/
theorem coprime_of_distinct_maximal (P : Fin 3 → Ideal R) (hmax : ∀ i, (P i).IsMaximal)
    (hinj : Function.Injective P) : ∀ i j, i ≠ j → IsCoprime (P i) (P j) := by
  intro i j hij
  haveI := hmax i
  haveI := hmax j
  exact Ideal.isCoprime_of_isMaximal (fun h => hij (hinj h))

end Necessity

section IncomingFamilies

/-- Left incoming patch family: amplitude `a` carried by `f` (the b = 0 section). -/
def leftFamily (H f a : R) : R := H + a * f

/-- Right incoming patch family: amplitude `b` carried by `g` (the a = 0 section). -/
def rightFamily (H g b : R) : R := H + b * g

theorem sectionAt_left (H f g a : R) : sectionAt H f g a 0 = leftFamily H f a := by
  unfold sectionAt leftFamily; ring

theorem sectionAt_right (H f g b : R) : sectionAt H f g 0 b = rightFamily H g b := by
  unfold sectionAt rightFamily; ring

/-- The full section is the two incoming families plus exactly the mixed term `a * b * f * g`. -/
theorem sectionAt_decompose (H f g a b : R) :
    sectionAt H f g a b = leftFamily H f a + rightFamily H g b - H + a * b * f * g := by
  unfold sectionAt leftFamily rightFamily; ring

/-- The a-jet at L does not depend on b. -/
theorem left_jet_independent_of_b (P : Ideal R) (m : ℕ) (H f g a b b' : R)
    (hf : f - 1 ∈ P ^ m) (hg : g ∈ P ^ m) :
    sectionAt H f g a b - sectionAt H f g a b' ∈ P ^ m := by
  have h := (P ^ m).sub_mem (incoming_left P m H f g a b hf hg)
    (incoming_left P m H f g a b' hf hg)
  rwa [show sectionAt H f g a b - (H + a) - (sectionAt H f g a b' - (H + a))
      = sectionAt H f g a b - sectionAt H f g a b' by ring] at h

/-- The b-jet at R does not depend on a. -/
theorem right_jet_independent_of_a (P : Ideal R) (m : ℕ) (H f g a a' b : R)
    (hf : f ∈ P ^ m) (hg : g - 1 ∈ P ^ m) :
    sectionAt H f g a b - sectionAt H f g a' b ∈ P ^ m := by
  have h := (P ^ m).sub_mem (incoming_right P m H f g a b hf hg)
    (incoming_right P m H f g a' b hf hg)
  rwa [show sectionAt H f g a b - (H + b) - (sectionAt H f g a' b - (H + b))
      = sectionAt H f g a b - sectionAt H f g a' b by ring] at h

/-- Interior interaction: at C the section deviates from the sum of the two incoming families
(less the common baseline H) by exactly the ticket `a * b`, to order m. -/
theorem interior_interaction (P : Ideal R) (m : ℕ) (H f g a b : R)
    (hf : f - 1 ∈ P ^ m) (hg : g - 1 ∈ P ^ m) :
    sectionAt H f g a b - (sectionAt H f g a 0 + sectionAt H f g 0 b - H) - a * b ∈ P ^ m := by
  have hfg : f * g - 1 ∈ P ^ m := by
    have he : f * g - 1 = (f - 1) * g + (g - 1) := by ring
    rw [he]
    exact (P ^ m).add_mem ((P ^ m).mul_mem_right _ hf) hg
  have he : sectionAt H f g a b - (sectionAt H f g a 0 + sectionAt H f g 0 b - H) - a * b
      = a * b * (f * g - 1) := by
    unfold sectionAt
    ring
  rw [he]
  exact (P ^ m).mul_mem_left _ hfg

/-- Coherence: any two choices of jets with the same prescribed reads give the same section
families modulo every mark power. -/
theorem sectionAt_congr (H a b f g f' g' : R) (P : Ideal R) (m : ℕ)
    (hff : f - f' ∈ P ^ m) (hgg : g - g' ∈ P ^ m) :
    sectionAt H f g a b - sectionAt H f' g' a b ∈ P ^ m := by
  have he : sectionAt H f g a b - sectionAt H f' g' a b
      = a * (f - f') + b * (g - g') + a * b * (f * (g - g') + g' * (f - f')) := by
    unfold sectionAt
    ring
  rw [he]
  exact (P ^ m).add_mem ((P ^ m).add_mem ((P ^ m).mul_mem_left a hff) ((P ^ m).mul_mem_left b hgg))
    ((P ^ m).mul_mem_left (a * b) ((P ^ m).add_mem ((P ^ m).mul_mem_left f hgg)
      ((P ^ m).mul_mem_left g' hff)))

end IncomingFamilies

section PatchToSection

variable {S : Type*} [CommRing S]

/-- The section family is a polynomial identity, hence exact under every ring homomorphism
(localisation, residue map, chart map, scalar extension). -/
theorem sectionAt_map (φ : R →+* S) (H f g a b : R) :
    φ (sectionAt H f g a b) = sectionAt (φ H) (φ f) (φ g) (φ a) (φ b) := by
  unfold sectionAt
  simp only [map_add, map_mul]

theorem centered_map (φ : R →+* S) (H f g a b : R) :
    φ (centered H f g a b) = centered (φ H) (φ f) (φ g) (φ a) (φ b) := by
  unfold centered
  simp only [map_add, map_sub, map_zero, sectionAt_map]

theorem sevenReturn_map (φ : R →+* S) (H f g : R) :
    φ (sevenReturn H f g) = sevenReturn (φ H) (φ f) (φ g) := by
  rw [sevenReturn_eq, sevenReturn_eq]
  simp only [map_mul, map_ofNat]

/-- Images of the two families under a ring homomorphism are families for the image marks. -/
theorem coprime_marks_interaction_map (M : Fin 3 → Ideal R)
    (hcop : ∀ i j, i ≠ j → IsCoprime (M i) (M j)) (m : ℕ) (φ : R →+* S) :
    ∃ f g : S, ∀ H a b : S,
      sectionAt H f g a b - (H + a) ∈ ((M 0).map φ) ^ m ∧
      sectionAt H f g a b - (H + b) ∈ ((M 1).map φ) ^ m ∧
      sectionAt H f g a b - (H + a + b + a * b) ∈ ((M 2).map φ) ^ m := by
  obtain ⟨f, g, hf0, hf1, hf2, hg0, hg1, hg2⟩ := coprime_marks_jets M hcop m
  have key (i : Fin 3) {x : R} (hx : x ∈ (M i) ^ m) : φ x ∈ ((M i).map φ) ^ m := by
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem φ hx
  have hf0' : φ f - 1 ∈ ((M 0).map φ) ^ m := by
    have h := key 0 hf0
    rwa [map_sub, map_one] at h
  have hf2' : φ f - 1 ∈ ((M 2).map φ) ^ m := by
    have h := key 2 hf2
    rwa [map_sub, map_one] at h
  have hg1' : φ g - 1 ∈ ((M 1).map φ) ^ m := by
    have h := key 1 hg1
    rwa [map_sub, map_one] at h
  have hg2' : φ g - 1 ∈ ((M 2).map φ) ^ m := by
    have h := key 2 hg2
    rwa [map_sub, map_one] at h
  exact ⟨φ f, φ g, fun H a b => ⟨incoming_left _ m H (φ f) (φ g) a b hf0' (key 0 hg0),
    incoming_right _ m H (φ f) (φ g) a b (key 1 hf1) hg1',
    interior _ m H (φ f) (φ g) a b hf2' hg2'⟩⟩

/-- Jet membership transports along a ring homomorphism that extends the evaluations. -/
theorem jets_transport {K : Type*} [CommRing K] (ev : Fin 3 → R →+* K) (φ : R →+* S)
    (ψ : Fin 3 → S →+* K) (hψ : ∀ i x, ψ i (φ x) = ev i x) (i : Fin 3) (m : ℕ) {x : R}
    (hx : x ∈ (RingHom.ker (ev i)) ^ m) : φ x ∈ (RingHom.ker (ψ i)) ^ m := by
  have hcomp : (ψ i).comp φ = ev i := by
    ext x
    rw [RingHom.comp_apply]
    exact hψ i x
  have hker : RingHom.ker (ev i) = (RingHom.ker (ψ i)).comap φ := by
    rw [← hcomp, ← RingHom.comap_ker (ψ i) φ]
  rw [hker] at hx
  have h := Ideal.le_comap_pow (K := RingHom.ker (ψ i)) φ m hx
  rwa [Ideal.mem_comap] at h

/-- The transported section has the transported jet. -/
theorem transported_interaction {K : Type*} [CommRing K] (ev : Fin 3 → R →+* K) (φ : R →+* S)
    (ψ : Fin 3 → S →+* K) (hψ : ∀ i x, ψ i (φ x) = ev i x) (m : ℕ) (H f g a b : R)
    (hf : sectionAt H f g a b - (H + a) ∈ (RingHom.ker (ev 0)) ^ m) :
    sectionAt (φ H) (φ f) (φ g) (φ a) (φ b) - (φ H + φ a) ∈ (RingHom.ker (ψ 0)) ^ m := by
  have h := jets_transport ev φ ψ hψ 0 m hf
  rwa [map_sub, sectionAt_map, map_add] at h

end PatchToSection

end Carrier

section OriginalChart

open AlgebraicGeometry GSTNativeLinearAxisChart GSTNativeEmbeddedLinearAxisPencil
  GSTNativeActualPrimeBank

universe u

-- The `GradedRing (grade σ K)` instance is not global (owner files do the same); this
-- changes instance resolution only, not the statement below.
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq

variable {σ K : Type u} [Field K]

/-- The common original carrier of the two families: the affine chart ring `Γ(X, U)` of the
honest projective scheme X on the linear axis, with the chart primes of three actual points as
marks.  The single geometric input is pairwise coprimality of those chart primes. -/
theorem original_chart_exact_interaction {X : Scheme.{u}}
    (e : X ⟶ Proj (grade (σ:=σ) (K:=K))) [IsClosedImmersion e]
    (axis : MvPolynomial σ K) (haxis : axis.IsHomogeneous 1)
    (hU : IsAffineOpen (embeddedU X e axis)) (x : Fin 3 → embeddedU X e axis)
    (hcop : ∀ i j, i ≠ j → IsCoprime (chartPrime hU (x i)) (chartPrime hU (x j)))
    (m : ℕ) :
    ∃ f g : embeddedA X e axis, ∀ H a b : embeddedA X e axis,
      sectionAt H f g a b - (H + a) ∈ (chartPrime hU (x 0)) ^ m ∧
      sectionAt H f g a b - (H + b) ∈ (chartPrime hU (x 1)) ^ m ∧
      sectionAt H f g a b - (H + a + b + a * b) ∈ (chartPrime hU (x 2)) ^ m :=
  coprime_marks_exact_interaction (fun i => chartPrime hU (x i)) hcop m

end OriginalChart

end GLMJanW11

#print axioms GLMJanW11.separators_of_coprime
#print axioms GLMJanW11.coprime_marks_jets
#print axioms GLMJanW11.coprime_marks_exact_interaction
#print axioms GLMJanW11.coprime_marks_sevenReturn_jets
#print axioms GLMJanW11.eval_kernels_coprime
#print axioms GLMJanW11.exact_interaction_via_coprime
#print axioms GLMJanW11.coprime_of_jet_contrast
#print axioms GLMJanW11.coprime_of_jet_contrast_pow
#print axioms GLMJanW11.marks_coprime_of_jets
#print axioms GLMJanW11.coprime_of_distinct_maximal
#print axioms GLMJanW11.sectionAt_left
#print axioms GLMJanW11.sectionAt_right
#print axioms GLMJanW11.sectionAt_decompose
#print axioms GLMJanW11.left_jet_independent_of_b
#print axioms GLMJanW11.right_jet_independent_of_a
#print axioms GLMJanW11.interior_interaction
#print axioms GLMJanW11.sectionAt_congr
#print axioms GLMJanW11.sectionAt_map
#print axioms GLMJanW11.centered_map
#print axioms GLMJanW11.sevenReturn_map
#print axioms GLMJanW11.coprime_marks_interaction_map
#print axioms GLMJanW11.jets_transport
#print axioms GLMJanW11.transported_interaction
#print axioms GLMJanW11.original_chart_exact_interaction
