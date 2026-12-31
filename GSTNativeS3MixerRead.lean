import Mathlib.Data.Matrix.Diagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact integer certificate for the actual free-base ordered-root S3 mixer.
Geometry and naturality are separate; see the 0453 GST research checkpoint. -/
open Matrix
namespace GSTNativeS3MixerRead

def orbitMinor : Matrix (Fin 5) (Fin 5) ℚ :=
  !![0,-14,380,-13144,445360;
     1,-10,390,-13080,445496;
     0,-10,386,-13080,445480;
     0,13,-380,13116,-445360;
     0,11,-380,13108,-445360]

def scaledInverse : Matrix (Fin 5) (Fin 5) ℚ :=
  !![-992192,1313280,-2200960,-1043392,-836672;
     218880,0,0,984960,-766080;
     255340,0,222680,271340,206740;
     -54720,0,0,-82080,27360;
     -1823,0,-190,-2623,607]

theorem orbit_left_inverse :
    scaledInverse * orbitMinor =
      (1313280 : ℚ) • (1 : Matrix (Fin 5) (Fin 5) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [orbitMinor, scaledInverse, Matrix.mul_apply, Fin.sum_univ_succ]


def mixer : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0,14,10,10,0,0;
     14,0,0,0,10,10;
     10,0,0,0,13,11;
     10,0,0,0,11,13;
     0,10,13,11,0,0;
     0,10,11,13,0,0]

def orbit : Fin 5 → Fin 6 → ℚ :=
  !![-1,0,1,0,0,0;
     10,-14,-10,-10,13,11;
     -396,380,390,386,-380,-380;
     13080,-13144,-13080,-13080,13116,13108;
     -445616,445360,445496,445480,-445360,-445360]

theorem orbit_step (k : Fin 4) :
    mixer.mulVec (orbit k.castSucc) = orbit k.succ := by
  funext i
  fin_cases k <;> fin_cases i <;>
    norm_num [mixer, orbit, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> decide

theorem orbit_minor_entry (i j : Fin 5) :
    orbitMinor i j = orbit j i.succ := by
  fin_cases i <;> fin_cases j <;> norm_num [orbitMinor, orbit] <;> decide

end GSTNativeS3MixerRead
