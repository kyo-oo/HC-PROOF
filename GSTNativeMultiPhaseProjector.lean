import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! Exact all-coordinate phase-bin averaging on the single coupled cover.
The geometric contact formula and primitive slice calibration are separate
receipts. The following identities do not presume either. -/
namespace GSTNativeMultiPhaseProjector
open scoped BigOperators
variable {R I : Type*} [CommRing R] [Fintype R] [DecidableEq I]

abbrev Weights (I R : Type*) := (I → R) → R → ℚ

/-- The read over the i-th phase-contact bin. -/
def read (i : I) (s : R) (w : Weights I R) (a : I → R) (j : R) : ℚ :=
  ∑ b : R, w (Function.update a i b) (j+s*(a i-b))

def phaseZero (w : Weights I R) : Prop := ∀ a, ∑ j : R, w a j = 0

/-- Uniform affine permutations on the phase group for a unit slope. -/
def affinePerm (k : R) (u : Rˣ) : R ≃ R where
  toFun b := k+(u:R)*b
  invFun y := (↑u⁻¹:R)*(y-k)
  left_inv b := by
    calc
      (↑u⁻¹:R)*(k+(u:R)*b-k) = ((↑u⁻¹:R)*(u:R))*b := by ring
      _ = b := by simp
  right_inv y := by
    calc
      k+(u:R)*((↑u⁻¹:R)*(y-k)) = k+((u:R)*(↑u⁻¹:R))*(y-k) := by ring
      _ = y := by simp

theorem read_same (i : I) (s : R) (w : Weights I R) (a : I → R) (j : R) :
    read i s (read i s w) a j = (Fintype.card R : ℚ)*read i s w a j := by
  unfold read
  calc
    (∑ b : R, ∑ c : R, w (Function.update (Function.update a i b) i c)
        (j+s*(a i-b)+s*((Function.update a i b) i-c))) =
      ∑ b : R, ∑ c : R, w (Function.update a i c) (j+s*(a i-c)) := by
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro c _
        rw [Function.update_idem, Function.update_self]
        congr 1
        ring
    _ = _ := by simp

theorem read_cross (i : I) (s t : R) (u : Rˣ) (hu : (u:R)=t-s)
    (w : Weights I R) (a : I → R) (j : R) :
    read i s (read i t w) a j = ∑ c : R, ∑ k : R, w (Function.update a i c) k := by
  unfold read
  calc
    (∑ b : R, ∑ c : R, w (Function.update (Function.update a i b) i c)
        (j+s*(a i-b)+t*((Function.update a i b) i-c))) =
      ∑ b : R, ∑ c : R, w (Function.update a i c) (j+s*a i-t*c+(u:R)*b) := by
        apply Finset.sum_congr rfl
        intro b _
        apply Finset.sum_congr rfl
        intro c _
        rw [Function.update_idem, Function.update_self, hu]
        congr 1
        ring
    _ = ∑ c : R, ∑ b : R, w (Function.update a i c) (j+s*a i-t*c+(u:R)*b) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      exact Fintype.sum_equiv (affinePerm (j+s*a i-t*c) u)
        (fun b => w (Function.update a i c) (j+s*a i-t*c+(u:R)*b))
        (fun k => w (Function.update a i c) k) (fun _ => rfl)

theorem read_cross_zero (i : I) (s t : R) (u : Rˣ) (hu : (u:R)=t-s)
    (w : Weights I R) (hw : phaseZero w) :
    read i s (read i t w) = 0 := by
  funext a j
  rw [read_cross i s t u hu, show (0 : Weights I R) a j = 0 from rfl]
  exact Finset.sum_eq_zero (fun c _ => hw (Function.update a i c))

theorem read_comm (i k : I) (hik : i ≠ k) (s t : R) (w : Weights I R) :
    read i s (read k t w) = read k t (read i s w) := by
  funext a j
  unfold read
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro b _
  rw [Function.update_comm hik, Function.update_of_ne hik.symm,
    Function.update_of_ne hik]
  congr 1
  ring

theorem read_preserves_phaseZero (i : I) (s : R) (w : Weights I R)
    (hw : phaseZero w) : phaseZero (read i s w) := by
  intro a
  unfold read
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  let e : R ≃ R := affinePerm (s*(a i-b)) 1
  have h : (∑ j : R, w (Function.update a i b) (j+s*(a i-b))) =
      ∑ j : R, w (Function.update a i b) j := by
    exact Fintype.sum_equiv e _ _ (fun j => by simp [e,affinePerm,add_comm])
  rw [h,hw]

/-- The phase-contact read, scaled as an actual local projector. -/
noncomputable def avg (i : I) (s : R) (w : Weights I R) : Weights I R :=
  fun a j => (Fintype.card R : ℚ)⁻¹ * read i s w a j

theorem avg_same (i : I) (s : R) (w : Weights I R) :
    avg i s (avg i s w) = avg i s w := by
  funext a j
  simp only [avg, read, ← Finset.mul_sum]
  have h := read_same i s w a j
  unfold read at h
  rw [h]
  have hn : (Fintype.card R : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem avg_cross_zero (i : I) (s t : R) (u : Rˣ) (hu : (u:R)=t-s)
    (w : Weights I R) (hw : phaseZero w) :
    avg i s (avg i t w) = 0 := by
  funext a j
  simp only [avg,read,← Finset.mul_sum]
  have h := congrFun (congrFun (read_cross_zero i s t u hu w hw) a) j
  unfold read at h
  change _ = 0 at h
  rw [h]
  simp

theorem avg_comm (i k : I) (hik : i ≠ k) (s t : R) (w : Weights I R) :
    avg i s (avg k t w) = avg k t (avg i s w) := by
  funext a j
  simp only [avg,read,← Finset.mul_sum]
  have h := congrFun (congrFun (read_comm i k hik s t w) a) j
  unfold read at h
  rw [h]

theorem avg_preserves_phaseZero (i : I) (s : R) (w : Weights I R)
    (hw : phaseZero w) : phaseZero (avg i s w) := by
  intro a
  simp only [avg,← Finset.mul_sum]
  rw [read_preserves_phaseZero i s w hw a,mul_zero]

/-- The actual averaging operation is rational linear. -/
noncomputable def avgMap (i : I) (s : R) : Weights I R →ₗ[ℚ] Weights I R where
  toFun := avg i s
  map_add' w v := by
    funext a j
    simp only [avg,read,Pi.add_apply,Finset.sum_add_distrib,mul_add]
  map_smul' c w := by
    funext a j
    simp only [avg,read,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,RingHom.id_apply]
    ring

@[simp] theorem avgMap_apply (i : I) (s : R) (w : Weights I R) :
    avgMap i s w = avg i s w := rfl

/-- For a finite list of pairwise unit-difference slopes, remove every
normalized bin average from the current phase-zero weight. -/
noncomputable def eraseBins {S:Type*} [Fintype S] (i : I) (slope : S → R)
    (w : Weights I R) : Weights I R :=
  w - ∑ k : S, avg i (slope k) w

theorem avg_eraseBins_zero {S : Type*} [Fintype S] [DecidableEq S] (i : I)
    (slope : S → R)
    (hdiff : ∀ k l, k ≠ l → ∃ u : Rˣ, (u:R) = slope l - slope k)
    (w : Weights I R) (hw : phaseZero w) (k : S) :
    avg i (slope k) (eraseBins i slope w) = 0 := by
  change avgMap i (slope k) (w - ∑ l : S, avg i (slope l) w) = 0
  rw [map_sub,map_sum]
  have h : (∑ l : S, avgMap i (slope k) (avg i (slope l) w)) =
      avg i (slope k) w := by
    rw [Finset.sum_eq_single k]
    · exact avg_same i (slope k) w
    · intro l _ hl
      obtain ⟨u,hu⟩ := hdiff k l hl.symm
      exact avg_cross_zero i (slope k) (slope l) u hu w hw
    · simp
  rw [h,avgMap_apply,sub_self]

theorem eraseBins_fixed {S : Type*} [Fintype S] (i : I) (slope : S → R)
    (w : Weights I R) (hw : ∀ k, avg i (slope k) w = 0) :
    eraseBins i slope w = w := by
  simp [eraseBins,hw]

theorem eraseBins_idempotent {S : Type*} [Fintype S] [DecidableEq S] (i : I)
    (slope : S → R)
    (hdiff : ∀ k l, k ≠ l → ∃ u : Rˣ, (u:R) = slope l - slope k)
    (w : Weights I R) (hw : phaseZero w) :
    eraseBins i slope (eraseBins i slope w) = eraseBins i slope w :=
  eraseBins_fixed i slope _ (avg_eraseBins_zero i slope hdiff w hw)

theorem avg_eraseBins_comm {S : Type*} [Fintype S] (i k : I) (hik : i ≠ k)
    (s : R) (slope : S → R) (w : Weights I R) :
    avg i s (eraseBins k slope w) = eraseBins k slope (avg i s w) := by
  change avgMap i s (w - ∑ l : S, avg k (slope l) w) =
    avg i s w - ∑ l : S, avg k (slope l) (avg i s w)
  rw [map_sub,map_sum,avgMap_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  exact avg_comm i k hik s (slope l) w

theorem eraseBins_comm {S : Type*} [Fintype S] (i k : I) (hik : i ≠ k)
    (slope : S → R) (w : Weights I R) :
    eraseBins i slope (eraseBins k slope w) = eraseBins k slope (eraseBins i slope w) := by
  unfold eraseBins
  -- Expand both double sums; distinct-coordinate average commute.
  simp_rw [← avgMap_apply]
  simp only [map_sub,map_sum]
  simp_rw [avgMap_apply]
  have h : (∑ l : S, ∑ n : S, avg i (slope l) (avg k (slope n) w)) =
      ∑ n : S, ∑ l : S, avg k (slope n) (avg i (slope l) w) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro l _
    exact avg_comm i k hik (slope l) (slope n) w
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,h]
  abel


theorem eraseBins_preserves_phaseZero {S : Type*} [Fintype S] (i : I) (slope : S → R)
    (w : Weights I R) (hw : phaseZero w) :
    phaseZero (eraseBins i slope w) := by
  intro a
  simp only [eraseBins,Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_apply]
  rw [Finset.sum_comm, hw a]
  have h (k : S) := avg_preserves_phaseZero i (slope k) w hw a
  simp [h]

noncomputable def eraseFold {S : Type*} [Fintype S] (slope : S → R)
    (l : List I) (w : Weights I R) : Weights I R :=
  l.foldr (fun i v => eraseBins i slope v) w

theorem eraseFold_preserves_phaseZero {S : Type*} [Fintype S] (slope : S → R)
    (l : List I) (w : Weights I R) (hw : phaseZero w) :
    phaseZero (eraseFold slope l w) := by
  induction l with
  | nil => exact hw
  | cons i l ih => exact eraseBins_preserves_phaseZero i slope _ ih

theorem eraseFold_zero {S : Type*} [Fintype S] [DecidableEq S] (slope : S → R)
    (hdiff : ∀ k l, k ≠ l → ∃ u : Rˣ, (u:R) = slope l - slope k)
    (l : List I) (hnd : l.Nodup) (w : Weights I R) (hw : phaseZero w) :
    ∀ i ∈ l, ∀ k, avg i (slope k) (eraseFold slope l w) = 0 := by
  induction l with
  | nil => simp
  | cons h l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hnd
    intro i hi k
    change avg i (slope k) (eraseBins h slope (eraseFold slope l w)) = 0
    rcases List.mem_cons.mp hi with he | hi
    · subst i
      exact avg_eraseBins_zero h slope hdiff _ (eraseFold_preserves_phaseZero slope l w hw) k
    · have hne : i ≠ h := fun he => hn (he ▸ hi)
      rw [avg_eraseBins_comm i h hne, ih hl i hi k]
      exact eraseBins_fixed h slope 0 (fun k => show avgMap h (slope k) 0 = 0 from map_zero _)

theorem eraseFold_fixed {S : Type*} [Fintype S] (slope : S → R)
    (l : List I) (w : Weights I R)
    (hw : ∀ i ∈ l, ∀ k, avg i (slope k) w = 0) :
    eraseFold slope l w = w := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change eraseBins i slope (eraseFold slope l w) = w
    rw [ih (fun h hh => hw h (List.mem_cons_of_mem _ hh))]
    exact eraseBins_fixed i slope w (hw i (List.mem_cons_self))

theorem eraseFold_idempotent {S : Type*} [Fintype S] [DecidableEq S] (slope : S → R)
    (hdiff : ∀ k l, k ≠ l → ∃ u : Rˣ, (u:R) = slope l - slope k)
    (l : List I) (hnd : l.Nodup) (w : Weights I R) (hw : phaseZero w) :
    eraseFold slope l (eraseFold slope l w) = eraseFold slope l w :=
  eraseFold_fixed slope l _ (eraseFold_zero slope hdiff l hnd w hw)

-- Gram action on the simultaneous zero-bin sector.

def gramStep (i : I) (s t u : R) (w : Weights I R) : Weights I R :=
  fun a j => read i s w a j + read i t w a j + read i u w a j - (Fintype.card R : ℚ)*w a j

def zeroSector (s t u : R) (w : Weights I R) : Prop :=
  ∀ i, read i s w = 0 ∧ read i t w = 0 ∧ read i u w = 0

theorem read_smul (i : I) (s : R) (c : ℚ) (w : Weights I R) :
    read i s (c • w) = c • read i s w := by
  funext a j
  simp [read, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]

theorem zeroSector_smul (s t u : R) (w : Weights I R) (hw : zeroSector s t u w) (c : ℚ) :
    zeroSector s t u (c • w) := by
  intro i
  obtain ⟨hs,ht,hu⟩ := hw i
  simp [read_smul,hs,ht,hu]

theorem gramStep_zeroSector (i : I) (s t u : R) (w : Weights I R)
    (hw : zeroSector s t u w) :
    gramStep i s t u w = (-(Fintype.card R:ℚ)) • w := by
  funext a j
  obtain ⟨hs,ht,hu⟩ := hw i
  simp [gramStep,hs,ht,hu,Pi.smul_apply,smul_eq_mul]

/-- Iterate local Gram steps in any coordinate order. -/
def gramFold (s t u : R) (l : List I) (w : Weights I R) : Weights I R :=
  l.foldr (fun i v => gramStep i s t u v) w

theorem gramFold_zeroSector (s t u : R) (l : List I) (w : Weights I R)
    (hw : zeroSector s t u w) :
    gramFold s t u l w = (-(Fintype.card R:ℚ))^l.length • w := by
  induction l with
  | nil => simp [gramFold]
  | cons i l ih =>
    change gramStep i s t u (gramFold s t u l w) = _
    rw [ih, gramStep_zeroSector i s t u _ (zeroSector_smul s t u w hw _),smul_smul]
    simp [pow_succ, mul_comm]

#print axioms read_same
#print axioms read_cross
#print axioms read_comm
#print axioms read_preserves_phaseZero
#print axioms avg_same
#print axioms avg_cross_zero
#print axioms avg_comm
#print axioms avg_preserves_phaseZero
#print axioms avg_eraseBins_zero
#print axioms eraseBins_idempotent
#print axioms avg_eraseBins_comm
#print axioms eraseBins_comm
#print axioms eraseFold_preserves_phaseZero
#print axioms eraseFold_zero
#print axioms eraseFold_idempotent
#print axioms gramFold_zeroSector
end GSTNativeMultiPhaseProjector
