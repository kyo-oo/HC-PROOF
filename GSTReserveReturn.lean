module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Ring

/-!
The satellite law on a full batch and on a chart with reserve holes.
The first proof uses only a combination producing the constant read.
The second uses a live successor at every edge. The two streams are
the even and odd slots of one finite chart, extended by zero.
-/
public noncomputable section
namespace GSTReserveReturn

section SameChart
variable {c : ℕ}
abbrev Read (c : ℕ) := Fin c → ℚ

/-- The pointwise formula of GSTExoticDefectOperator.defectOperator_apply. -/
def edge (κ x : Read c) (i : Fin c) : ℚ :=
  κ i * (if h : i.val + 1 < c then
    κ ⟨i.val+1,h⟩ * x ⟨i.val+1,h⟩ else 0)

theorem edge_rigidity (κ : Read c) (π : Fin c ≃ Fin c)
    (h : (fun _ => (1 : ℚ)) ∘ π - edge κ ((fun _ => 1) ∘ π) =
      (fun _ : Fin c => (1 : ℚ))) :
    ∀ x, edge κ x = 0 := by
  intro x
  funext i
  have e := congrFun h i
  simp only [Pi.sub_apply, Function.comp_apply, sub_eq_self, edge] at e
  change edge κ x i = 0
  unfold edge
  split <;> rename_i hi
  · rw [dif_pos hi, mul_one] at e
    rw [← mul_assoc, e, zero_mul]
  · exact mul_zero _

/-- Checking each column suffices. No matching native columns are an input.
The combination can be restricted to a single constant read. -/
theorem batch_rigidity {ι : Type*} (κ : Read c) (π : Fin c ≃ Fin c)
    (r : ι → Read c) (s : Finset ι) (a : ι → ℚ)
    (h1 : ∀ i, ∑ j ∈ s, a j * r j i = 1)
    (hs : ∀ j ∈ s, (r j ∘ π) - edge κ (r j ∘ π) = r j) :
    ∀ x, edge κ x = 0 := by
  apply edge_rigidity κ π
  funext i
  have h := Finset.sum_congr (s₁ := s) rfl
    (fun j hj => congrArg (fun z : ℚ => a j * z) (congrFun (hs j hj) i))
  simp only [Pi.sub_apply, Function.comp_apply, edge] at h ⊢
  split <;> rename_i hi
  · simp only [dif_pos hi, mul_sub, Finset.sum_sub_distrib, h1] at h
    have hm : ∀ (u v : ℚ) (k : Fin c),
        ∑ j ∈ s, a j * (u * (v * r j k)) = u * (v * 1) := by
      intro u v k
      calc
        _ = ∑ j ∈ s, u * (v * (a j * r j k)) := by
          apply Finset.sum_congr rfl
          intros
          ring
        _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, h1]
    rw [hm] at h
    exact h
  · simp
end SameChart

abbrev Stream := ℕ → ℚ
abbrev Chart := Stream × Stream
def below (n : ℕ) (x : Stream) := ∀ i, n ≤ i → x i = 0
def fits (n : ℕ) (w : Chart) := below (n+1) w.1 ∧ below n w.2
def tail (x : Stream) : Stream := fun i => x (i+1)
def E (w : Chart) : Chart := (w.2, tail w.1)
def wave (w : Chart) : ℕ → Chart
  | 0 => w
  | k+1 => E (wave w k)

theorem even_wave (w : Chart) (k i : ℕ) :
    (wave w (2*k)).1 i = w.1 (i+k) ∧
    (wave w (2*k)).2 i = w.2 (i+k) := by
  induction k generalizing i with
  | zero => simp [wave]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, wave, wave]
    exact (show i+1+k = i+(k+1) by omega) ▸
      (show (wave w (2*k)).1 (i+1) = w.1 (i+1+k) ∧
        (wave w (2*k)).2 (i+1) = w.2 (i+1+k) from ih (i+1))

theorem terminate {n : ℕ} {w : Chart} (h : fits n w) :
    wave w (2*n+1) = 0 := by
  rw [wave]
  apply Prod.ext
  · funext i
    exact (even_wave w n i).2.trans (h.2 _ (by omega))
  · funext i
    exact (even_wave w n (i+1)).1.trans (h.1 _ (by omega))

theorem last_survives (n : ℕ) :
    ∃ w, fits n w ∧ (wave w (2*n)).1 0 = 1 := by
  refine ⟨(fun i => if i = n then 1 else 0, 0), ⟨?_, fun _ _ => rfl⟩, ?_⟩
  · intro i hi
    exact if_neg (by omega)
  · rw [(even_wave _ _ _).1]
    simp

variable (π : ℕ ≃ ℕ)
def prepare (x : Stream) : Chart := (x, x ∘ π - x)
def ship (w : Chart) : Chart := (w.1 ∘ π, w.2)
def sent (x : Stream) := ship π (prepare π x)
def land (x : Stream) := sent π x - E (sent π x)
def charge (w : Chart) : Stream :=
  w.2 - (w.1 ∘ π - w.1 - tail (w.1 ∘ π))

theorem physical {x : Stream} {n : ℕ} (hπ : ∀ i, n ≤ i → π i = i)
    (hx : below (n+1) x) : fits n (sent π x) ∧ fits n (land π x) := by
  have ha : below (n+1) (x ∘ π) := by
    intro i hi
    rw [Function.comp_apply, hπ i (by omega), hx i hi]
  have hb : below n (x ∘ π - x) := by
    intro i hi
    rw [Pi.sub_apply, Function.comp_apply, hπ i hi, sub_self]
  refine ⟨⟨ha,hb⟩, ?_, ?_⟩
  · intro i hi
    change (x ∘ π) i - (x ∘ π - x) i = 0
    rw [ha _ hi, hb _ (by omega), sub_zero]
  · intro i hi
    change (x ∘ π - x) i - (x ∘ π) (i+1) = 0
    rw [hb i hi, ha _ (by omega), sub_zero]

theorem return_read (x : Stream) : (land π x).1 = x :=
  sub_sub_cancel _ _

theorem charge_exact (w : Chart) :
    charge π w = 0 ↔ land π w.1 = w := by
  have ho : (land π w.1).2 = (w.1 ∘ π - w.1 - tail (w.1 ∘ π)) := rfl
  rw [charge, sub_eq_zero, ← ho]
  exact ⟨fun h => Prod.ext (return_read π w.1) h.symm,
    fun h => (congrArg Prod.snd h).symm⟩

theorem carried (x : Stream) :
    charge π (E (sent π x)) = charge π (sent π x) := by
  have hz := (charge_exact π (land π x)).mpr (by rw [return_read])
  funext i
  have h := congrFun hz i
  simp only [charge, land, E, tail, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub,
    Function.comp_apply, Pi.zero_apply] at h ⊢
  apply sub_eq_zero.mp
  rw [← neg_zero, ← h]
  ring

theorem detected (y : Stream) : charge π (0,y) = y := by
  funext i
  simp [charge, tail]

theorem waves_fit {n : ℕ} {w : Chart} (h : fits n w) (k : ℕ) :
    fits n (wave w k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [wave]
    exact ⟨fun i hi => ih.2 i (by omega), fun i hi => ih.1 (i+1) (by omega)⟩

theorem live_charge {n : ℕ} (hn : 0 < n) :
    ∃ w, fits n w ∧ charge π w 0 = 1 := by
  let y : Stream := fun i => if i = 0 then 1 else 0
  refine ⟨(0,y), ⟨fun _ _ => rfl, ?_⟩, ?_⟩
  · intro i hi
    exact if_neg (by omega)
  · rw [detected]
    simp [y]

end GSTReserveReturn
#print axioms GSTReserveReturn.waves_fit
#print axioms GSTReserveReturn.live_charge
#print axioms GSTReserveReturn.batch_rigidity
#print axioms GSTReserveReturn.terminate
#print axioms GSTReserveReturn.last_survives
#print axioms GSTReserveReturn.physical
#print axioms GSTReserveReturn.return_read
#print axioms GSTReserveReturn.charge_exact
#print axioms GSTReserveReturn.carried
#print axioms GSTReserveReturn.detected
