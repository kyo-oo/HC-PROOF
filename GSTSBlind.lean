module
public import GSTSNullPacket

/-! A single calibrated register for an unmarked batch. Overlaps of any order
are allowed. The physical first row is reused after every vertical descent. -/
@[expose] public section
namespace GSTSConstructionField.Blind
open NullCollision

def pack : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + 3 * pack ds

def bias : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + 3 * bias n

def scan : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n+1, k => (-signal (row k 0)) :: scan n (k / 3)

theorem first (k r : ℕ) (hr : r ≤ 2) :
    -signal (row (r + 3*k) 0) = (r : ℤ) - 1 := by
  induction k with
  | zero =>
    have h : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases h with h|h|h <;> subst r <;> decide +kernel
  | succ k ih =>
    rw [show r + 3*(k+1) = r + 3*k + 3^1 by omega, stable _ 1 0 (by decide)]
    exact ih

theorem recover (ds : List ℤ) (h : ∀ d ∈ ds, -1 ≤ d ∧ d ≤ 1) :
    let k := (pack ds + bias ds.length).toNat
    0 ≤ pack ds + (bias ds.length : ℤ) ∧ scan ds.length k = ds := by
  induction ds with
  | nil => simp [scan, pack, bias]
  | cons d ds ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨hd, ht⟩ := h
    obtain ⟨hn, hs⟩ := ih ht
    let t := (pack ds + bias ds.length).toNat
    let r := (d + 1).toNat
    have hr : r ≤ 2 := by unfold r; omega
    have e : pack (d :: ds) + (bias (d :: ds).length : ℤ) = ↑(r + 3*t) := by
      simp only [pack, List.length_cons, bias, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
        Nat.cast_ofNat, r, t]
      omega
    dsimp only
    rw [e, Int.toNat_natCast]
    refine ⟨by omega, ?_⟩
    rw [List.length_cons, scan, first t r hr, show (r+3*t)/3 = t by omega,
      show (r : ℤ) - 1 = d by unfold r; omega]
    exact congrArg (List.cons d) hs

variable {A H : Type*} [AddCommGroup H]
def wire : List (A → ℤ) → A → ℤ
  | [] => 0
  | f :: fs => f + (wire fs + wire fs + wire fs)

theorem null_wire (cl : (A → ℤ) →+ H) (fs : List (A → ℤ))
    (hz : ∀ f ∈ fs, cl f = 0) : cl (wire fs) = 0 := by
  induction fs with
  | nil => simp [wire]
  | cons f fs ih =>
    simp only [List.forall_mem_cons] at hz
    rw [wire, map_add, map_add, map_add, hz.1, ih hz.2]
    simp

theorem value (fs : List (A → ℤ)) (x : A) :
    wire fs x = pack (fs.map (fun f => f x)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [wire, Pi.add_apply, List.map_cons, pack, ih]
    omega

def mask (n : ℕ) (w : A → ℤ) (s : List ℤ) (x : A) : ℤ :=
  if scan n ((w x + bias n).toNat) = s then 1 else 0

theorem blind (cl : (A → ℤ) →+ H) (fs : List (A → ℤ))
    (hz : ∀ f ∈ fs, cl f = 0)
    (hb : ∀ f ∈ fs, ∀ x, -1 ≤ f x ∧ f x ≤ 1) :
    cl (wire fs) = 0 ∧ ∀ s x, mask fs.length (wire fs) s x =
      if fs.map (fun f => f x) = s then 1 else 0 := by
  refine ⟨null_wire cl fs hz, ?_⟩
  intro s x
  have h := (recover (fs.map (fun f => f x)) (by
    intro d hd
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hd
    exact hb f hf x)).2
  simp only [List.length_map] at h
  unfold mask
  rw [value, h]

theorem split_wire (cl : (A → ℤ) →+ H) (fs : List (A → ℤ)) (g : A → ℤ)
    (hz : ∀ f ∈ fs, cl f = 0)
    (hb : ∀ f ∈ fs, ∀ x, -1 ≤ f x ∧ f x ≤ 1)
    (hg : cl g = 0) (bg : ∀ x, -1 ≤ g x ∧ g x ≤ 1) (s : List ℤ) :
    let part := mask (g :: fs).length (wire (g :: fs))
    mask fs.length (wire fs) s = part (-1 :: s) + part (0 :: s) + part (1 :: s) := by
  have old := (blind cl fs hz hb).2
  have new := (blind cl (g :: fs) (by simp only [List.forall_mem_cons]; exact ⟨hg,hz⟩)
    (by simp only [List.forall_mem_cons]; exact ⟨bg,hb⟩)).2
  funext x
  dsimp only [Pi.add_apply]
  rw [old, new, new, new]
  have h := bg x
  have e : g x = -1 ∨ g x = 0 ∨ g x = 1 := by omega
  rcases e with e|e|e <;> simp [e]

end GSTSConstructionField.Blind
#print axioms GSTSConstructionField.Blind.blind
#print axioms GSTSConstructionField.Blind.split_wire
