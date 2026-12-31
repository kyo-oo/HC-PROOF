import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
namespace GSTNativeActualTopOrientationBank
open scoped BigOperators
variable {T F C : Type*} [Fintype T] [DecidableEq T]

def boundary (c : F → T → ℚ) (a : T → ℚ) (f : F) : ℚ :=
  ∑ t, c f t * a t

theorem actual_row (c : F → T → ℚ) (l r : F → T) (ε : T → ℚ)
    (η : F → ℚ) (hne : ∀ f, l f ≠ r f)
    (hc : ∀ f t, c f t = if t = l f then η f * ε t
       else if t = r f then -(η f * ε t) else 0)
    (a : T → ℚ) (f : F) :
    boundary c a f = η f * (ε (l f) * a (l f) - ε (r f) * a (r f)) := by
  classical
  unfold boundary
  calc
    (∑ t, c f t * a t) =
        ∑ t, ((if t = l f then η f * ε t * a t else 0) -
          (if t = r f then η f * ε t * a t else 0)) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [hc]
      by_cases hl : t = l f
      · subst t
        simp [hne f]
      · by_cases hr : t = r f
        · subst t
          simp [Ne.symm (hne f)]
        · simp [hl, hr]
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      simp
      ring

theorem fundamental_cycle (c : F → T → ℚ) (l r : F → T) (ε : T → ℚ)
    (η : F → ℚ) (hne : ∀ f, l f ≠ r f)
    (hc : ∀ f t, c f t = if t = l f then η f * ε t
       else if t = r f then -(η f * ε t) else 0)
    (hunit : ∀ t, ε t * ε t = 1) (f : F) :
    boundary c ε f = 0 := by
  rw [actual_row c l r ε η hne hc, hunit, hunit]
  ring

inductive FacetPath (l r : F → T) : T → T → Prop
  | refl (t) : FacetPath l r t t
  | edge (f) : FacetPath l r (l f) (r f)
  | symm {u v} : FacetPath l r u v → FacetPath l r v u
  | trans {u v w} : FacetPath l r u v → FacetPath l r v w → FacetPath l r u w

theorem path_normalized_eq (c : F → T → ℚ) (l r : F → T) (ε : T → ℚ)
    (η : F → ℚ) (hne : ∀ f, l f ≠ r f)
    (hc : ∀ f t, c f t = if t = l f then η f * ε t
       else if t = r f then -(η f * ε t) else 0)
    (hη : ∀ f, η f ≠ 0) (a : T → ℚ)
    (ha : ∀ f, boundary c a f = 0) {u v : T} (p : FacetPath l r u v) :
    ε u * a u = ε v * a v := by
  induction p with
  | refl => rfl
  | edge f =>
    have hh := ha f
    rw [actual_row c l r ε η hne hc] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (hη f))
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem complete_top_cycle_bank (c : F → T → ℚ) (l r : F → T) (ε : T → ℚ)
    (η : F → ℚ) (hne : ∀ f, l f ≠ r f)
    (hc : ∀ f t, c f t = if t = l f then η f * ε t
       else if t = r f then -(η f * ε t) else 0)
    (hη : ∀ f, η f ≠ 0) (hunit : ∀ t, ε t * ε t = 1)
    (label : T → C) (rep : C → T)
    (hpath : ∀ t, FacetPath l r t (rep (label t)))
    (hlabel : ∀ f, label (l f) = label (r f))
    (a : T → ℚ) :
    (∀ f, boundary c a f = 0) ↔ ∃ w : C → ℚ, ∀ t, a t = ε t * w (label t) := by
  constructor
  · intro ha
    refine ⟨fun i => ε (rep i) * a (rep i), ?_⟩
    intro t
    change a t = ε t * (ε (rep (label t)) * a (rep (label t)))
    rw [← path_normalized_eq c l r ε η hne hc hη a ha (hpath t),
      ← mul_assoc, hunit, one_mul]
  · rintro ⟨w, hw⟩ f
    rw [actual_row c l r ε η hne hc, hw (l f), hw (r f),
      ← mul_assoc, ← mul_assoc, hunit, hunit, hlabel f, sub_self, mul_zero]


theorem local_disk_unit (c : F → T → ℚ) (l r : F → T) (ε : T → ℚ)
    (η : F → ℚ) (hne : ∀ f, l f ≠ r f)
    (hc : ∀ f t, c f t = if t = l f then η f * ε t
       else if t = r f then -(η f * ε t) else 0)
    (hη : ∀ f, η f ≠ 0) (hunit : ∀ t, ε t * ε t = 1)
    (a : T → ℚ) (ha : ∀ f, boundary c a f = 0)
    (t₀ : T) (hcal : a t₀ = ε t₀) (t : T)
    (p : FacetPath l r t t₀) : a t = ε t := by
  have he := path_normalized_eq c l r ε η hne hc hη a ha p
  rw [hcal, hunit] at he
  calc
    a t = (ε t * ε t) * a t := by rw [hunit, one_mul]
    _ = ε t * (ε t * a t) := mul_assoc _ _ _
    _ = ε t := by rw [he, mul_one]

omit [Fintype T] [DecidableEq T] in theorem component_coordinates_unique (ε : T → ℚ)
    (hunit : ∀ t, ε t * ε t = 1) (label : T → C) (rep : C → T)
    (hrep : ∀ i, label (rep i) = i) (w v : C → ℚ)
    (h : ∀ t, ε t * w (label t) = ε t * v (label t)) :
    w = v := by
  funext i
  have hh := h (rep i)
  rw [hrep] at hh
  calc
    w i = ε (rep i) * (ε (rep i) * w i) := by rw [← mul_assoc, hunit, one_mul]
    _ = ε (rep i) * (ε (rep i) * v i) := by rw [hh]
    _ = v i := by rw [← mul_assoc, hunit, one_mul]


def linkDifference (r s : T) : T → ℚ :=
  fun t => (if t = r then 1 else 0) - (if t = s then 1 else 0)

theorem linkDifference_balanced (r s : T) :
    ∑ t, linkDifference r s t = 0 := by
  classical
  simp [linkDifference, Finset.sum_sub_distrib]

/-- A rank-one nonzero reduced zero-chain space on a finite discrete link
forces precisely two points, without any sphere or PL assumptions. -/
theorem rankOne_link_two_points (g : T → ℚ)
    (hg : ∑ t, g t = 0) (hn : ∃ r, g r ≠ 0)
    (hspan : ∀ a : T → ℚ, (∑ t, a t = 0) → ∃ k : ℚ, ∀ t, a t = k * g t) :
    ∃ r s : T, r ≠ s ∧ ∀ t, t = r ∨ t = s := by
  classical
  obtain ⟨r, hr⟩ := hn
  have hs : ∃ s : T, s ≠ r := by
    by_contra! h
    have hh : (∑ t, g t) = g r := by
      rw [Finset.sum_eq_single r]
      · intro b _ hbr
        exact False.elim (hbr (h b))
      · simp
    exact hr (hh.symm.trans hg)
  obtain ⟨s, hs⟩ := hs
  refine ⟨r, s, hs.symm, ?_⟩
  intro t
  by_contra! ht
  obtain ⟨k, hk⟩ := hspan (linkDifference r s) (linkDifference_balanced r s)
  obtain ⟨j, hj⟩ := hspan (linkDifference r t) (linkDifference_balanced r t)
  have hk_r := hk r
  simp [linkDifference, hs.symm] at hk_r
  have hk_t := hk t
  simp [linkDifference, ht.1, ht.2] at hk_t
  have hk_nonzero : k ≠ 0 := by
    intro hk0
    rw [hk0, zero_mul] at hk_r
    norm_num at hk_r
  have hg_t : g t = 0 := hk_t.resolve_left hk_nonzero
  have hj_t := hj t
  simp [linkDifference, ht.1, hg_t] at hj_t

end GSTNativeActualTopOrientationBank


