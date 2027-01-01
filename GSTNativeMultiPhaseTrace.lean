import GSTNativeMultiPhaseProjector
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Explicit diagonal trace evaluation for actual distinct-coordinate
phase-bin average products. This is the standard coordinate-basis sum,
not an inference of geometric class identification. -/
namespace GSTNativeMultiPhaseTrace
open scoped BigOperators
open GSTNativeMultiPhaseProjector

variable {R I : Type*} [CommRing R] [Fintype R] [DecidableEq R]
  [Fintype I] [DecidableEq I]

noncomputable def avgFold (l : List (I × R)) (w : Weights I R) : Weights I R :=
  l.foldr (fun z v => avg z.1 z.2 v) w

def impulse (a : I → R) (j : R) : Weights I R :=
  fun b k => if b=a ∧ k=j then 1 else 0

def constantImpulse (a : I → R) : Weights I R :=
  fun b _ => if b=a then 1 else 0

/-- A coordinate untouched by every operation retains its initial mismatch. -/
theorem mismatch_vanish (l : List (I × R)) (w : Weights I R)
    (a : I → R) (i : I) (hi : i ∉ l.map Prod.fst)
    (hw : ∀ b k, b i ≠ a i → w b k = 0)
    (b : I → R) (k : R) (hne : b i ≠ a i) :
    avgFold l w b k = 0 := by
  induction l generalizing b k with
  | nil => exact hw b k hne
  | cons z l ih =>
    have hz : i ≠ z.1 := by
      intro h
      exact hi (by simp [h])
    have ht : i ∉ l.map Prod.fst := by
      intro h
      exact hi (by simp [h])
    change avg z.1 z.2 (avgFold l w) b k = 0
    unfold avg GSTNativeMultiPhaseProjector.read
    have hsum : (∑ c : R, avgFold l w (Function.update b z.1 c)
        (k+z.2*(b z.1-c))) = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      apply ih ht
      rwa [Function.update_of_ne hz]
    rw [hsum,mul_zero]

/-- For distinct active coordinates, an impulse can return to its initial
coordinate label only by choosing the unchanged value at each step.
This gives its exact diagonal coefficient, independent of phase slopes. -/
theorem diagonal_of_coordinate_impulse (l : List (I × R))
    (hnd : (l.map Prod.fst).Nodup) (w : Weights I R) (a : I → R)
    (hw : ∀ b k, b ≠ a → w b k = 0) (j : R) :
    avgFold l w a j = (Fintype.card R : ℚ)⁻¹^l.length * w a j := by
  induction l with
  | nil => simp [avgFold]
  | cons z l ih =>
    have hn : z.1 ∉ l.map Prod.fst := (List.nodup_cons.mp hnd).1
    have htail : (l.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
    change avg z.1 z.2 (avgFold l w) a j = _
    unfold avg GSTNativeMultiPhaseProjector.read
    have hsum : (∑ b : R, avgFold l w (Function.update a z.1 b)
        (j+z.2*(a z.1-b))) = avgFold l w a j := by
      rw [Finset.sum_eq_single (a z.1)]
      · simp
      · intro b _ hb
        apply mismatch_vanish l w a z.1 hn
        · intro v k hv
          exact hw v k (fun he => hv (congrFun he z.1))
        · simpa using hb
      · simp
    rw [hsum,ih htail]
    simp only [List.length_cons,pow_succ]
    ring

theorem full_diagonal (l : List (I × R)) (hnd : (l.map Prod.fst).Nodup)
    (a : I → R) (j : R) :
    avgFold l (impulse a j) a j = (Fintype.card R : ℚ)⁻¹^l.length := by
  rw [diagonal_of_coordinate_impulse l hnd (impulse a j) a
    (by intro b k hb; simp [impulse,hb]) j]
  simp [impulse]

theorem constant_diagonal (l : List (I × R)) (hnd : (l.map Prod.fst).Nodup)
    (a : I → R) (j : R) :
    avgFold l (constantImpulse a) a j = (Fintype.card R : ℚ)⁻¹^l.length := by
  rw [diagonal_of_coordinate_impulse l hnd (constantImpulse a) a
    (by intro b k hb; simp [constantImpulse,hb]) j]
  simp [constantImpulse]

/-- Standard coordinate trace over the full phase bank. -/
theorem full_diagonal_sum (l : List (I × R)) (hnd : (l.map Prod.fst).Nodup) :
    (∑ a : I → R, ∑ j : R, avgFold l (impulse a j) a j) =
      (Fintype.card R : ℚ)^(Fintype.card I+1) *
        (Fintype.card R : ℚ)⁻¹^l.length := by
  simp [full_diagonal l hnd,Fintype.card_pi,pow_succ,mul_assoc]

/-- Standard coordinate trace over the invariant phase-constant bank. -/
theorem constant_diagonal_sum (l : List (I × R)) (hnd : (l.map Prod.fst).Nodup) :
    (∑ a : I → R, avgFold l (constantImpulse a) a 0) =
      (Fintype.card R : ℚ)^(Fintype.card I) *
        (Fintype.card R : ℚ)⁻¹^l.length := by
  simp [constant_diagonal l hnd,Fintype.card_pi]

theorem phase_zero_trace_difference (l : List (I × R))
    (hnd : (l.map Prod.fst).Nodup) :
    (∑ a : I → R, ∑ j : R, avgFold l (impulse a j) a j) -
      (∑ a : I → R, avgFold l (constantImpulse a) a 0) =
      ((Fintype.card R : ℚ)-1) * (Fintype.card R : ℚ)^(Fintype.card I) *
        (Fintype.card R : ℚ)⁻¹^l.length := by
  rw [full_diagonal_sum l hnd,constant_diagonal_sum l hnd,pow_succ]
  ring

#print axioms mismatch_vanish
#print axioms diagonal_of_coordinate_impulse
#print axioms full_diagonal_sum
#print axioms constant_diagonal_sum
#print axioms phase_zero_trace_difference
end GSTNativeMultiPhaseTrace
