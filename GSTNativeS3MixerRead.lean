import Mathlib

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

end GSTNativeS3MixerRead
