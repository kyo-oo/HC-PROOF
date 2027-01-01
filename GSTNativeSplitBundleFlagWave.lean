import Mathlib
namespace GSTNativeSplitBundleFlagWave
variable {A : Type*} [AddCommGroup A]
def altFlag (f : ℕ → A) : ℕ → A
  | 0 => 0
  | n+1 => f 0 - altFlag (fun i => f (i+1)) n
def flagCap (g z : ℕ → A) : ℕ → A
  | 0 => z 0
  | n+1 => g 0 - flagCap (fun i => g (i+1)) (fun i => z (i+1)) n
variable {W C : Type*} [AddCommGroup W] [AddCommGroup C]
theorem telescope_receipts (d : W →+ C) (w : ℕ → W) (g z : ℕ → C)
    (h : ∀ j, d (w j) = z j - g j + z (j+1)) (n : ℕ) :
    d (altFlag w n) = z 0 - flagCap g z n := by
  induction n generalizing w g z with
  | zero => simp [altFlag, flagCap]
  | succ n ih =>
    simp only [altFlag, flagCap, map_sub]
    rw [h 0, ih (fun i => w (i+1)) (fun i => g (i+1)) (fun i => z (i+1)) (fun j => by simpa [Nat.add_assoc] using h (j+1))]
    abel
theorem flagCap_eq_alt (g z : ℕ → C) (n : ℕ) (h : z n = g n) :
    flagCap g z n = altFlag g (n+1) := by
  induction n generalizing g z with
  | zero => simpa [flagCap, altFlag] using h
  | succ n ih =>
    simp only [flagCap, altFlag]
    rw [ih (fun i => g (i+1)) (fun i => z (i+1)) h]
    rfl
theorem splitBundleFlag_boundary (d : W →+ C) (w : ℕ → W) (g z : ℕ → C)
    (h : ∀ j, d (w j) = z j - g j + z (j+1)) (n : ℕ) (ht : z n = g n) :
    d (altFlag w n) = z 0 - altFlag g (n+1) := by
  rw [telescope_receipts d w g z h, flagCap_eq_alt g z n ht]
#print axioms telescope_receipts
#print axioms splitBundleFlag_boundary
end GSTNativeSplitBundleFlagWave
