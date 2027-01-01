/-
GLMJanW12.lean — GLM-PROPOSED, unchecked (January work order, Wave 1, worker 2: the
interacting interior of the centered native patch).

GLM-PROPOSED unchecked. Mathlib-only: this file imports `Mathlib` and nothing else. The owner's
definitions `sectionAt`, `centered`, `sevenReturn` are copied verbatim from
`GSTNativeCenteredPatchBirth.lean` (lines 11, 12-14, 73-74) into this namespace so that the
statements below compare line by line with the owner's; no owner name is used. Checking requires
the pinned Lean/Mathlib toolchain (Lean 4.33.0-rc2), which this worker was not permitted to run.
Every declaration is GLM-PROPOSED: none is a statement of the owner. The file contains no proof
placeholder, no kernel-bridging tactic, no native decision procedure, no new postulate, no
changed target. Nothing here is a statement about Hodge classes.

Contents (all abstract ring algebra on the owner's carrier `R` with three evaluations to `K`):
§A nonadditivity: `H_ab − H_a0 − H_0b + H_00 = a·b·f·g`; the center reads `a + b + a·b`.
§B the 14 coefficient, abstractly, with its general weighted form.
§C jet independence: the left mark sees only `a`, the right mark only `b`; sharp order-m
   receipts for the interior `f·g` at the three marks; additivity of the amplitudes at the
   center fails exactly when `a·b` lies in the mark power.
§D the owner's evaluated setting: each mark ideal is maximal, the separation hypothesis is
   equivalent to pairwise distinct mark ideals, the jet-derived family `(1−g, 1−f, f·g)` is a
   mask family for the three marks (live on exactly its own marks), and the characteristic
   caveat for the scaled section `14·f·g`.
§E ideal coherence with a cut ideal `J` on the SAME ring: if (H1) every minimal prime of `J`
   is one of the mark ideals and (H2) the owner's local length-one receipt holds at every mark,
   then `J` is exactly the intersection of the mark ideals; hence the interior `f·g·v` lies in
   `J` for every `v` in the center's mark ideal, and the jet-derived family satisfies the full
   mask statement (sum clears exactly its own marks into `J`). Neither (H1) nor (H2) follows
   from the jets; the report records an exact counter-instance for the failure of (H1).
-/
import Mathlib

namespace GLMJanW12

/-! ### §A. The owner's definitions, verbatim, and the nonadditivity identity -/

section A
variable {R : Type*} [CommRing R]

/-- Verbatim copy of `GSTNativeCenteredPatchBirth.sectionAt` (GSTNativeCenteredPatchBirth.lean:11). -/
def sectionAt (H f g a b : R) : R := H+a*f+b*g+a*b*f*g

/-- Verbatim copy of `GSTNativeCenteredPatchBirth.centered` (GSTNativeCenteredPatchBirth.lean:12-14). -/
def centered (H f g a b : R) : R :=
  sectionAt H f g a b - sectionAt H f g a 0 -
    sectionAt H f g 0 b + sectionAt H f g 0 0

/-- Verbatim copy of `GSTNativeCenteredPatchBirth.sevenReturn` (GSTNativeCenteredPatchBirth.lean:73-74). -/
def sevenReturn (H f g : R) : R :=
  4*centered H f g 2 1 + 3*centered H f g 1 2

/-- A1 (owner's `centered_eq`, :16). The nonadditivity: the mixed section minus the two incoming
sections plus the baseline is exactly `a*b*f*g`. -/
theorem centered_eq (H f g a b : R) : centered H f g a b = a*b*f*g := by
  unfold centered sectionAt
  ring

/-- A2. The same identity with the incoming patches written as sections `H + a*f`, `H + b*g`. -/
theorem nonadditivity_incoming (H f g a b : R) :
    sectionAt H f g a b - (H + a*f) - (H + b*g) + H = a*b*f*g := by
  unfold sectionAt
  ring

/-- A3. The center reads `a + b + a*b`: the defect of the additive model `H + a + b` is
`a*(f-1) + b*(g-1) + a*b*(f*g-1)`, which lies in `P^m` as soon as `f - 1` and `g - 1` do. -/
theorem center_read (H f g a b : R) :
    sectionAt H f g a b - (H + a + b + a*b) = a*(f-1) + b*(g-1) + a*b*(f*g-1) := by
  unfold sectionAt
  ring

end A

/-! ### §B. The 14 coefficient, abstractly -/

section B
variable {R : Type*} [CommRing R]

/-- B1. General weighted centered combination: weights times amplitudes, times `f*g`. -/
theorem weighted_centered (H f g w₁ w₂ a₁ b₁ a₂ b₂ : R) :
    w₁ * centered H f g a₁ b₁ + w₂ * centered H f g a₂ b₂ =
      (w₁*a₁*b₁ + w₂*a₂*b₂) * (f*g) := by
  rw [centered_eq, centered_eq]
  ring

/-- B2 (owner's `sevenReturn_eq`, :76). The seven-return section is exactly `14*f*g`. -/
theorem sevenReturn_eq (H f g : R) : sevenReturn H f g = 14*f*g := by
  unfold sevenReturn
  rw [centered_eq, centered_eq]
  ring

/-- B3. The coefficient: `4*(2*1) + 3*(1*2) = 14 = 2*7` (seven copies of amplitude two). -/
theorem fourteen_coefficient : (4*(2*1) + 3*(1*2) : ℕ) = 14 := by decide
theorem fourteen_eq_two_seven : (14 : ℕ) = 2*7 := by decide

/-- B4. The seven-return section does not depend on the baseline `H`. -/
theorem sevenReturn_independent_of_H (H H' f g : R) : sevenReturn H f g = sevenReturn H' f g := by
  rw [sevenReturn_eq, sevenReturn_eq]

end B

/-! ### §C. Jet independence and sharp order-m receipts at the marks -/

section C
variable {R : Type*} [CommRing R]

/-- C1. Jet independence at the left mark: with `g ∈ P^m` (no hypothesis on `f`), the left jet
of the section depends only on `a`. -/
theorem left_jet_depends_only_on_a (P : Ideal R) (m : ℕ) (H f g a b b' : R) (hg : g ∈ P ^ m) :
    sectionAt H f g a b - sectionAt H f g a b' ∈ P ^ m := by
  have he : sectionAt H f g a b - sectionAt H f g a b' = (b - b') * (g * (1 + a*f)) := by
    unfold sectionAt
    ring
  rw [he]
  exact (P ^ m).mul_mem_left _ ((P ^ m).mul_mem_right _ hg)

/-- C2. Jet independence at the right mark: with `f ∈ P^m` (no hypothesis on `g`), the right jet
of the section depends only on `b`. -/
theorem right_jet_depends_only_on_b (P : Ideal R) (m : ℕ) (H f g a a' b : R) (hf : f ∈ P ^ m) :
    sectionAt H f g a b - sectionAt H f g a' b ∈ P ^ m := by
  have he : sectionAt H f g a b - sectionAt H f g a' b = (a - a') * (f * (1 + b*g)) := by
    unfold sectionAt
    ring
  rw [he]
  exact (P ^ m).mul_mem_left _ ((P ^ m).mul_mem_right _ hf)

/-- C3 (owner's `incoming_left`, :20). -/
theorem incoming_left_mem (P : Ideal R) (m : ℕ) (H f g a b : R)
    (hf : f - 1 ∈ P ^ m) (hg : g ∈ P ^ m) :
    sectionAt H f g a b - (H + a) ∈ P ^ m := by
  have he : sectionAt H f g a b - (H + a) = a*(f-1) + b*g + a*b*f*g := by
    unfold sectionAt
    ring
  rw [he]
  exact (P ^ m).add_mem ((P ^ m).add_mem ((P ^ m).mul_mem_left _ hf)
    ((P ^ m).mul_mem_left _ hg)) ((P ^ m).mul_mem_left _ hg)

/-- C4 (owner's `incoming_right`, :32). -/
theorem incoming_right_mem (P : Ideal R) (m : ℕ) (H f g a b : R)
    (hf : f ∈ P ^ m) (hg : g - 1 ∈ P ^ m) :
    sectionAt H f g a b - (H + b) ∈ P ^ m := by
  have he : sectionAt H f g a b - (H + b) = b*(g-1) + a*f*(1 + b*g) := by
    unfold sectionAt
    ring
  rw [he]
  exact (P ^ m).add_mem ((P ^ m).mul_mem_left _ hg)
    ((P ^ m).mul_mem_right _ ((P ^ m).mul_mem_left _ hf))

/-- C5. Sharpness at a mark where `f` reads one: `f*g ∈ P^m` exactly when `g ∈ P^m`.
The interior inherits the incoming order at that mark and adds none. -/
theorem mul_mem_pow_iff_of_one (P : Ideal R) (m : ℕ) (f g : R) (hf : f - 1 ∈ P ^ m) :
    f*g ∈ P ^ m ↔ g ∈ P ^ m := by
  constructor
  · intro h
    have he : g = f*g - (f-1)*g := by ring
    rw [he]
    exact (P ^ m).sub_mem h ((P ^ m).mul_mem_right _ hf)
  · intro h
    exact (P ^ m).mul_mem_left _ h

/-- C6. At a mark where both incoming jets read one, so does their product. -/
theorem mul_sub_one_mem_pow (P : Ideal R) (m : ℕ) (f g : R)
    (hf : f - 1 ∈ P ^ m) (hg : g - 1 ∈ P ^ m) : f*g - 1 ∈ P ^ m := by
  have he : f*g - 1 = (f-1)*g + (g-1) := by ring
  rw [he]
  exact (P ^ m).add_mem ((P ^ m).mul_mem_right _ hf) hg

/-- C7. Conversely, the interior's receipt at a mark and one incoming receipt give the other. -/
theorem one_sub_mul_mem_pow_of_left (P : Ideal R) (m : ℕ) (f g : R)
    (h : f*g - 1 ∈ P ^ m) (hf : f - 1 ∈ P ^ m) : g - 1 ∈ P ^ m := by
  have he : g - 1 = (f*g - 1) - (f-1)*g := by ring
  rw [he]
  exact (P ^ m).sub_mem h ((P ^ m).mul_mem_right _ hf)

/-- C8 (owner's `interior`, :39): at the center the section reads `H + a + b + a*b`. -/
theorem interior_mem (P : Ideal R) (m : ℕ) (H f g a b : R)
    (hf : f - 1 ∈ P ^ m) (hg : g - 1 ∈ P ^ m) :
    sectionAt H f g a b - (H + a + b + a*b) ∈ P ^ m := by
  rw [center_read]
  have hfg : f*g - 1 ∈ P ^ m := mul_sub_one_mem_pow P m f g hf hg
  exact (P ^ m).add_mem ((P ^ m).add_mem ((P ^ m).mul_mem_left _ hf)
    ((P ^ m).mul_mem_left _ hg)) ((P ^ m).mul_mem_left _ hfg)

/-- C9. Additivity of the amplitudes at the center (the model `H + a + b`) fails exactly when
`a*b` does not lie in the mark power: the nonadditivity IS the center defect. -/
theorem center_additive_iff (P : Ideal R) (m : ℕ) (H f g a b : R)
    (hf : f - 1 ∈ P ^ m) (hg : g - 1 ∈ P ^ m) :
    sectionAt H f g a b - (H + a + b) ∈ P ^ m ↔ a*b ∈ P ^ m := by
  have h := interior_mem P m H f g a b hf hg
  constructor
  · intro h2
    have he : a*b = (sectionAt H f g a b - (H + a + b)) -
        (sectionAt H f g a b - (H + a + b + a*b)) := by ring
    rw [he]
    exact (P ^ m).sub_mem h2 h
  · intro h2
    have he : sectionAt H f g a b - (H + a + b) =
        (sectionAt H f g a b - (H + a + b + a*b)) + a*b := by ring
    rw [he]
    exact (P ^ m).add_mem h h2

end C

/-! ### §D. The owner's evaluated setting: marks, mask values, characteristic caveat -/

section D
variable {R K : Type*} [CommRing R] [Field K]

/-- D1. Every mark ideal (a kernel of an evaluation onto the field) is prime. -/
theorem mark_isPrime (ev : R →+* K) : (RingHom.ker ev).IsPrime := RingHom.ker_isPrime ev

/-- D2. A common section `c` makes each evaluation surjective, hence each mark ideal maximal
with residue field `K`: the marks are closed `K`-points of `Spec R`. -/
theorem ev_surjective (ev : Fin 3 → R →+* K) (c : K →+* R) (hc : ∀ i x, ev i (c x) = x)
    (i : Fin 3) : Function.Surjective (ev i) := fun y => ⟨c y, hc i y⟩

theorem mark_isMaximal (ev : Fin 3 → R →+* K) (c : K →+* R) (hc : ∀ i x, ev i (c x) = x)
    (i : Fin 3) : (RingHom.ker (ev i)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (ev_surjective ev c hc i)

/-- D3. The owner's separation hypothesis is equivalent to pairwise distinct mark ideals. -/
theorem separation_iff_distinct (ev : Fin 3 → R →+* K) (c : K →+* R)
    (hc : ∀ i x, ev i (c x) = x) :
    (∀ i j, i ≠ j → ∃ v : R, ev i v ≠ ev j v) ↔
      ∀ i j, i ≠ j → RingHom.ker (ev i) ≠ RingHom.ker (ev j) := by
  constructor
  · intro hsep i j hij hker
    obtain ⟨v, hv⟩ := hsep i j hij
    apply hv
    have hev : ∀ x, ev i x = ev j x := by
      intro x
      have hx : x - c (ev i x) ∈ RingHom.ker (ev i) := by
        rw [RingHom.mem_ker, map_sub, hc]
        ring
      rw [hker, RingHom.mem_ker, map_sub, hc] at hx
      -- `hx : ev j x - ev i x = 0`
      exact (sub_eq_zero.mp hx).symm
    rw [hev v]
  · intro hne i j hij
    by_contra h
    push_neg at h
    have hker : RingHom.ker (ev i) = RingHom.ker (ev j) := by
      apply Ideal.ext
      intro x
      rw [RingHom.mem_ker, RingHom.mem_ker, h x]
    exact hne i j hij hker

/-- D4. An order-`m` receipt with `1 ≤ m` determines the value at the mark. -/
theorem val_of_pow_mem (ev : R →+* K) (m : ℕ) (hm : 1 ≤ m) {x y : R}
    (h : x - y ∈ (RingHom.ker ev) ^ m) : ev x = ev y := by
  have h' : x - y ∈ RingHom.ker ev := (Ideal.pow_le_self (Nat.pos_iff_ne_zero.mp hm)) h
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h'
  exact h'

/-- D5. The owner's order-`m` jet conclusions (`exact_interaction`, `m ≥ 1`) give the first-order
values used below. -/
theorem values_of_jets (ev : Fin 3 → R →+* K) (m : ℕ) (hm : 1 ≤ m) (f g : R)
    (hf : ∀ i, f - (if i = 1 then 0 else 1) ∈ (RingHom.ker (ev i)) ^ m)
    (hg : ∀ i, g - (if i = 0 then 0 else 1) ∈ (RingHom.ker (ev i)) ^ m) :
    (∀ i, ev i f = if i = 1 then 0 else 1) ∧ (∀ i, ev i g = if i = 0 then 0 else 1) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [val_of_pow_mem (ev i) m hm (hf i)]
    fin_cases i <;> simp
  · rw [val_of_pow_mem (ev i) m hm (hg i)]
    fin_cases i <;> simp

/-- D6. The jet-derived mask family: `1 - g` selects the left mark, `1 - f` the right mark, and
the interacting interior `f*g` the center. -/
def maskOf (f g : R) : Fin 3 → R :=
  fun j => if j = 0 then 1 - g else if j = 1 then 1 - f else f*g

theorem maskOf_val (ev : Fin 3 → R →+* K) (f g : R)
    (hf : ∀ i, ev i f = if i = 1 then 0 else 1) (hg : ∀ i, ev i g = if i = 0 then 0 else 1)
    (i j : Fin 3) : ev i (maskOf f g j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [maskOf, hf, hg, map_sub, map_mul]

theorem mask_sum_val (ev : Fin 3 → R →+* K) (f g : R)
    (hf : ∀ i, ev i f = if i = 1 then 0 else 1) (hg : ∀ i, ev i g = if i = 0 then 0 else 1)
    (T : Finset (Fin 3)) (i : Fin 3) :
    ev i (∑ j ∈ T, maskOf f g j) = if i ∈ T then 1 else 0 := by
  rw [map_sum]
  simp only [maskOf_val ev f g hf hg]
  simp

/-- D7. Live property: the `T`-sum of the jet-derived masks avoids the mark ideal of `i`
exactly when `i ∈ T` (the `live` clause of the owner's `Masks`, PR5 GSTAstraProjection.lean:201). -/
theorem mask_sum_live (ev : Fin 3 → R →+* K) (f g : R)
    (hf : ∀ i, ev i f = if i = 1 then 0 else 1) (hg : ∀ i, ev i g = if i = 0 then 0 else 1)
    (T : Finset (Fin 3)) (i : Fin 3) :
    (∑ j ∈ T, maskOf f g j) ∉ RingHom.ker (ev i) ↔ i ∈ T := by
  by_cases hi : i ∈ T
  · simp only [hi, iff_true]
    intro h
    have hv := RingHom.mem_ker.mp h
    rw [mask_sum_val ev f g hf hg T i, if_pos hi] at hv
    exact absurd hv.symm (by simp)
  · simp only [hi, iff_false]
    intro h
    exact h ((RingHom.mem_ker).mpr
      (by rw [mask_sum_val ev f g hf hg T i, if_neg hi]))

/-- D8. Characteristic caveat. The scaled seven-return section `14*f*g` reads `(14 : K)` at a
mark where `f, g` read one; it is live there exactly when `(14 : K) ≠ 0`. The unscaled interior
`f*g` reads one and is live in every characteristic. -/
theorem fourteen_val (ev : R →+* K) (m : ℕ) (hm : 1 ≤ m) (f g : R)
    (hf : f - 1 ∈ (RingHom.ker ev) ^ m) (hg : g - 1 ∈ (RingHom.ker ev) ^ m) :
    ev (14 * f * g) = 14 := by
  have h1 : ev f = 1 := by rw [val_of_pow_mem ev m hm hf, map_one]
  have h2 : ev g = 1 := by rw [val_of_pow_mem ev m hm hg, map_one]
  rw [map_mul, map_mul, h1, h2, mul_one, mul_one]
  exact map_ofNat ev 14

theorem fourteen_live (ev : R →+* K) (m : ℕ) (hm : 1 ≤ m) (f g : R)
    (hf : f - 1 ∈ (RingHom.ker ev) ^ m) (hg : g - 1 ∈ (RingHom.ker ev) ^ m)
    (h14 : (14 : K) ≠ 0) : (14 * f * g : R) ∉ RingHom.ker ev := by
  intro h
  rw [RingHom.mem_ker, fourteen_val ev m hm f g hf hg] at h
  exact h14 h

theorem interior_val (ev : R →+* K) (m : ℕ) (hm : 1 ≤ m) (f g : R)
    (hf : f - 1 ∈ (RingHom.ker ev) ^ m) (hg : g - 1 ∈ (RingHom.ker ev) ^ m) :
    ev (f * g) = 1 := by
  have h1 : ev f = 1 := by rw [val_of_pow_mem ev m hm hf, map_one]
  have h2 : ev g = 1 := by rw [val_of_pow_mem ev m hm hg, map_one]
  rw [map_mul, h1, h2, mul_one]

theorem interior_live (ev : R →+* K) (m : ℕ) (hm : 1 ≤ m) (f g : R)
    (hf : f - 1 ∈ (RingHom.ker ev) ^ m) (hg : g - 1 ∈ (RingHom.ker ev) ^ m) :
    (f * g : R) ∉ RingHom.ker ev := by
  intro h
  rw [RingHom.mem_ker, interior_val ev m hm f g hf hg] at h
  exact absurd h (by simp)

end D

/-! ### §E. Ideal coherence with a cut ideal on the same ring -/

section E
variable {R : Type*} [CommRing R] {B : Type*} [Fintype B] [DecidableEq B]

/-- E1 (ideal-coherence receipt). Let `J` be an ideal of the same ring and `P` a finite family of
maximal ideals (the marks) containing `J`, such that
(H1) every minimal prime of `J` is one of the `P b`, and
(H2) at every `P b` the local length-one receipt `J.map = maximalIdeal` holds (the hypothesis of
the owner's `GSTNativeLocalCutGeneration.localized_cut_length`, GSTNativeLocalCutGeneration.lean:81).
Then `J` is exactly the intersection of the mark ideals. (H1) is not implied by the jets: see the
report's counter-instance. -/
theorem cut_eq_inf_marks (J : Ideal R) (P : B → Ideal R) (hmax : ∀ b, (P b).IsMaximal)
    (hle : ∀ b, J ≤ P b)
    (hmin : ∀ Q ∈ J.minimalPrimes, ∃ b, Q = P b)
    (hlen : ∀ b, J.map (algebraMap R (Localization.AtPrime (P b))) =
      IsLocalRing.maximalIdeal (Localization.AtPrime (P b))) :
    ∀ x, x ∈ J ↔ ∀ b, x ∈ P b := by
  classical
  haveI : ∀ b, (P b).IsMaximal := hmax
  intro x
  constructor
  · intro h b
    exact hle b h
  · intro hx
    by_cases hB : IsEmpty B
    · haveI := hB
      by_contra hxJ
      obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J
        (fun h => hxJ (by rw [h]; exact Submodule.mem_top))
      obtain ⟨Q, hQ, hQM⟩ := J.exists_minimalPrimes_le hJM
      obtain ⟨b, _⟩ := hmin Q hQ
      exact (hB.false b).elim
    · obtain ⟨b₀⟩ := not_isEmpty_iff.mp hB
      by_contra hxJ
      -- each mark clears `x` into `J` by the local receipt
      have hclear : ∀ b, ∃ t : R, t ∉ P b ∧ t * x ∈ J := by
        intro b
        have h1 : algebraMap R (Localization.AtPrime (P b)) x ∈
            IsLocalRing.maximalIdeal (Localization.AtPrime (P b)) :=
          (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime (P b)) (P b) x).mpr
            (hx b)
        rw [← hlen b] at h1
        rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (P b).primeCompl] at h1
        obtain ⟨t, ht, htx⟩ := h1
        exact ⟨t, Ideal.mem_primeCompl_iff.mp ht, htx⟩
      choose t ht htx using hclear
      -- the product of the clearing elements clears `x` and avoids every mark
      have hsx : (∏ b, t b) * x ∈ J := by
        have he : (∏ b, t b) * x = (t b₀ * x) * ∏ b ∈ Finset.univ.erase b₀, t b := by
          rw [← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ b₀)]
          ring
        rw [he]
        exact J.mul_mem_right _ (htx b₀)
      have hsP : ∀ b, (∏ c, t c) ∉ P b := by
        intro b hb
        obtain ⟨c, _, hc⟩ := (Ideal.IsPrime.prod_mem_iff).mp hb
        exact ht c hc
      -- so `J + (s)` is proper, hence sits in a maximal ideal, which must be a mark
      have hne : J + Ideal.span {(∏ b, t b)} ≠ ⊤ := by
        intro h
        have h1 : (1 : R) ∈ J + Ideal.span {(∏ b, t b)} := by
          rw [h]; exact Submodule.mem_top
        rw [Submodule.add_eq_sup] at h1
        obtain ⟨j, hj, r, hr, hr'⟩ := (Submodule.mem_sup).mp h1
        obtain ⟨u, hu⟩ := (dvd_iff_exists_eq_mul_left).mp (Ideal.mem_span_singleton.mp hr)
        apply hxJ
        have hkey : x = (j + r) * x := by rw [hr', one_mul]
        rw [hkey, add_mul, show r * x = u * ((∏ b, t b) * x) from by rw [hu]; ring]
        exact J.add_mem (J.mul_mem_right _ hj) (J.mul_mem_left _ hsx)
      obtain ⟨M, hM, hleM⟩ := Ideal.exists_le_maximal (J + Ideal.span {(∏ b, t b)}) hne
      rw [Submodule.add_eq_sup] at hleM
      have hJM : J ≤ M := le_trans le_sup_left hleM
      obtain ⟨Q, hQ, hQM⟩ := J.exists_minimalPrimes_le hJM
      obtain ⟨b, hb⟩ := hmin Q hQ
      have hPb : P b = M := by
        -- R-D (038): the instance is the hypothesis `hmax b`, not `inferInstanceAs` (whose
        -- expected type carried metavariables, CI 411:15).
        apply (hmax b).eq_of_le hM.ne_top
        rw [← hb]
        exact hQM
      have hsM : (∏ b, t b) ∈ M :=
        hleM (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
      rw [← hPb] at hsM
      exact hsP b hsM

end E

/-! ### §F. The interacting interior is a cut mask of the same cut (under (H1), (H2)) -/

section F
variable {R K : Type*} [CommRing R] [Field K]

-- R-D (038): the STATEMENTS of F1/F3 write `Localization.AtPrime (RingHom.ker (ev i))`, which
-- needs the instance `(RingHom.ker (ev i)).IsPrime` at statement-elaboration time (D1, `mark_isPrime`).
-- The `haveI` inside the proofs comes too late for that (CI 433/434/459/460). Owner pattern,
-- e.g. GSTNativeHomogeneousBilinearPencil.lean:20. Statements below are textually untouched.
attribute [local instance] RingHom.ker_isPrime

/-- F1. Under (H1) and (H2) at the three mark ideals, the interacting interior clears the
center's mark ideal into the cut: `f*g*v ∈ J` for every `v` in the center's mark ideal,
whenever the incoming jets vanish at the other two marks (first order suffices). -/
theorem interior_is_cut_mask (ev : Fin 3 → R →+* K) (c : K →+* R) (hc : ∀ i x, ev i (c x) = x)
    (J : Ideal R)
    (hle : ∀ i, J ≤ RingHom.ker (ev i))
    (hmin : ∀ Q ∈ J.minimalPrimes, ∃ i, Q = RingHom.ker (ev i))
    (hlen : ∀ i, J.map (algebraMap R (Localization.AtPrime (RingHom.ker (ev i)))) =
      IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker (ev i))))
    (f g v : R) (hv : v ∈ RingHom.ker (ev 2)) (hf : f ∈ RingHom.ker (ev 1))
    (hg : g ∈ RingHom.ker (ev 0)) : f * g * v ∈ J := by
  haveI : ∀ i, (RingHom.ker (ev i)).IsPrime := fun i => mark_isPrime (ev i)
  have hcut := cut_eq_inf_marks J (fun i => RingHom.ker (ev i))
    (fun i => mark_isMaximal ev c hc i) hle hmin hlen
  apply (hcut _).mpr
  intro i
  fin_cases i
  · exact (RingHom.ker (ev 0)).mul_mem_right _ ((RingHom.ker (ev 0)).mul_mem_left _ hg)
  · exact (RingHom.ker (ev 1)).mul_mem_right _ ((RingHom.ker (ev 1)).mul_mem_right _ hf)
  · exact (RingHom.ker (ev 2)).mul_mem_left _ hv

/-- F2. The interior is live at the center whenever both incoming jets read one there. -/
theorem interior_not_in_center (ev : Fin 3 → R →+* K) (m : ℕ) (hm : 1 ≤ m) (f g : R)
    (hf : f - 1 ∈ (RingHom.ker (ev 2)) ^ m) (hg : g - 1 ∈ (RingHom.ker (ev 2)) ^ m) :
    (f * g : R) ∉ RingHom.ker (ev 2) := interior_live (ev 2) m hm f g hf hg

/-- F3. Full mask statement for the jet-derived family on the same ring and the same cut: for
every subset `T` of the marks, the `T`-sum clears exactly the marks of `T` into `J`
(the `push` clause of the owner's `Masks`, PR5 GSTAstraProjection.lean:202). -/
theorem jet_masks (ev : Fin 3 → R →+* K) (c : K →+* R) (hc : ∀ i x, ev i (c x) = x)
    (J : Ideal R)
    (hle : ∀ i, J ≤ RingHom.ker (ev i))
    (hmin : ∀ Q ∈ J.minimalPrimes, ∃ i, Q = RingHom.ker (ev i))
    (hlen : ∀ i, J.map (algebraMap R (Localization.AtPrime (RingHom.ker (ev i)))) =
      IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker (ev i))))
    (f g : R)
    (hf : ∀ i, ev i f = if i = 1 then 0 else 1) (hg : ∀ i, ev i g = if i = 0 then 0 else 1)
    (T : Finset (Fin 3)) (v : R) :
    (∑ j ∈ T, maskOf f g j) * v ∈ J ↔ ∀ i ∈ T, v ∈ RingHom.ker (ev i) := by
  haveI : ∀ i, (RingHom.ker (ev i)).IsPrime := fun i => mark_isPrime (ev i)
  have hcut := cut_eq_inf_marks J (fun i => RingHom.ker (ev i))
    (fun i => mark_isMaximal ev c hc i) hle hmin hlen
  constructor
  · intro h i hi
    exact ((RingHom.ker_isPrime (ev i)).mem_or_mem (hle i h)).resolve_left
      ((mask_sum_live ev f g hf hg T i).mpr hi)
  · intro hv
    apply (hcut _).mpr
    intro i
    rw [Finset.sum_mul]
    apply Submodule.sum_mem
    intro j hj
    rcases eq_or_ne j i with rfl | hne
    · exact (RingHom.ker (ev j)).mul_mem_left _ (hv j hj)
    · have hval : ev i (maskOf f g j) = 0 := by
        rw [maskOf_val ev f g hf hg, if_neg (fun h => hne h.symm)]
      exact (RingHom.ker (ev i)).mul_mem_right _ ((RingHom.mem_ker).mpr hval)

end F

#print axioms centered_eq
#print axioms nonadditivity_incoming
#print axioms center_read
#print axioms weighted_centered
#print axioms sevenReturn_eq
#print axioms fourteen_coefficient
#print axioms left_jet_depends_only_on_a
#print axioms right_jet_depends_only_on_b
#print axioms mul_mem_pow_iff_of_one
#print axioms mul_sub_one_mem_pow
#print axioms interior_mem
#print axioms center_additive_iff
#print axioms mark_isPrime
#print axioms mark_isMaximal
#print axioms separation_iff_distinct
#print axioms val_of_pow_mem
#print axioms values_of_jets
#print axioms maskOf_val
#print axioms mask_sum_val
#print axioms mask_sum_live
#print axioms fourteen_val
#print axioms fourteen_live
#print axioms interior_val
#print axioms interior_live
#print axioms cut_eq_inf_marks
#print axioms interior_is_cut_mask
#print axioms interior_not_in_center
#print axioms jet_masks

end GLMJanW12
