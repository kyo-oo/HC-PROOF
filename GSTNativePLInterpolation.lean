import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import GSTNativeTinyAffineAvoidance

/-! Native vertex interpolation: actual continuous normal-chart simplices,
all faces compatible, with quantitative control from the same common
small-chain margin. -/
open scoped BigOperators
noncomputable section
namespace GSTNativePLInterpolation
abbrev Delta (n : ℕ) := stdSimplex ℝ (Fin (n+1))
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def lin {n : ℕ} (f : C(Delta n,E)) : C(Delta n,E) :=
  ⟨fun w => ∑ i : Fin (n+1), w i • f (stdSimplex.vertex (S := ℝ) i), by
    apply continuous_finset_sum
    intro i _
    exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const⟩

theorem lin_close {n : ℕ} (f : C(Delta n,E)) (ε : ℝ)
    (h : ∀ x y : Delta n, ‖f x-f y‖≤ε) (w : Delta n) : ‖lin f w-f w‖≤ε :=
  GSTNativeTinyAffineAvoidance.barycentric_close (fun i => w i)
    (fun i => f (stdSimplex.vertex (S := ℝ) i)) (f w) ε
    (stdSimplex.zero_le w) (stdSimplex.sum_eq_one w) (fun i => h _ _)

def straight {n : ℕ} (f : C(Delta n,E)) : C(Delta n × ℝ,E) :=
  ⟨fun p => f p.1 + p.2 • (lin f p.1-f p.1),
    (f.continuous.comp continuous_fst).add
      (continuous_snd.smul (((lin f).continuous.comp continuous_fst).sub
        (f.continuous.comp continuous_fst)))⟩

theorem straight_close {n : ℕ} (f : C(Delta n,E)) (ε : ℝ) (hε : 0≤ε)
    (h : ∀ x y : Delta n, ‖f x-f y‖≤ε) (w : Delta n) {s : ℝ} (hs0 : 0≤s) (hs1 : s≤1) :
    ‖straight f (w,s)-f w‖≤ε :=
  GSTNativeTinyAffineAvoidance.straight_close (f w) (lin f w) ε s hε (lin_close f ε h w) hs0 hs1
/-- Natural for arbitrary simplex operators (including repetitions),
not merely for faces. This is the actual barycentric regrouping law. -/
theorem barycentric_map {m n : ℕ} (θ : Fin (m+1) → Fin (n+1))
    (w : stdSimplex ℝ (Fin (m+1))) (v : Fin (n+1) → E) :
    (∑ j, (stdSimplex.map (S := ℝ) θ w : Fin (n+1) → ℝ) j • v j) =
      ∑ i, (w : Fin (m+1) → ℝ) i • v (θ i) := by
  classical
  simp_rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  calc
    _ = ∑ j : Fin (n+1), ∑ i ∈ Finset.univ.filter (fun i : Fin (m+1) => θ i = j), (w : Fin (m+1) → ℝ) i • v (θ i) := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.sum_fiberwise Finset.univ θ (fun i => (w : Fin (m+1) → ℝ) i • v (θ i))

def op {m n : ℕ} (θ : Fin (m+1) → Fin (n+1)) : C(Delta m, Delta n) :=
  ⟨stdSimplex.map (S := ℝ) θ, stdSimplex.continuous_map θ⟩

theorem lin_map {m n : ℕ} (θ : Fin (m+1) → Fin (n+1)) (f : C(Delta n,E)) :
    lin (f.comp (op θ))=(lin f).comp (op θ) := by
  ext w
  change (∑ i, (w : Fin (m+1) → ℝ) i • f (stdSimplex.map (S := ℝ) θ (stdSimplex.vertex (S := ℝ) i))) =
    ∑ j, (stdSimplex.map (S := ℝ) θ w : Fin (n+1) → ℝ) j • f (stdSimplex.vertex (S := ℝ) j)
  simp_rw [stdSimplex.map_vertex]
  exact (barycentric_map θ w (fun j => f (stdSimplex.vertex (S := ℝ) j))).symm

theorem straight_map {m n : ℕ} (θ : Fin (m+1) → Fin (n+1)) (f : C(Delta n,E)) (w : Delta m) (s : ℝ) :
    straight (f.comp (op θ)) (w,s) = straight f (op θ w,s) := by
  change f (op θ w) + s • (lin (f.comp (op θ)) w - f (op θ w)) =
    f (op θ w) + s • (lin f (op θ w)-f (op θ w))
  simp only [lin_map,ContinuousMap.comp_apply]

def timeWeight {n : ℕ} (ε : Fin (n+1) → ℝ) : C(Delta n,ℝ) :=
  ⟨fun w => ∑ i, w i * ε i, by
    apply continuous_finset_sum
    intro i _
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const⟩

theorem timeWeight_map {m n : ℕ} (θ : Fin (m+1) → Fin (n+1)) (ε : Fin (n+1) → ℝ) (w : Delta m) :
    timeWeight (ε ∘ θ) w = timeWeight ε (op θ w) := by
  change (∑ i, w i * ε (θ i)) = ∑ j, (stdSimplex.map (S := ℝ) θ w : Fin (n+1) → ℝ) j * ε j
  simpa only [smul_eq_mul] using (barycentric_map (E := ℝ) θ w ε).symm

theorem timeWeight_mem_Icc {n : ℕ} (ε : Fin (n+1) → ℝ) (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1) (w : Delta n) : timeWeight ε w ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · change 0 ≤ ∑ i : Fin (n+1), w i * ε i
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (stdSimplex.zero_le w i) (hε i).1)
  · change (∑ i, w i * ε i) ≤ 1
    rw [← stdSimplex.sum_eq_one w]
    exact Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (stdSimplex.zero_le w i) (hε i).2)

def translate {n : ℕ} (a : E) (f : C(Delta n,E)) : C(Delta n,E) := ⟨fun w => f w + a, f.continuous.add continuous_const⟩

theorem lin_translate {n : ℕ} (a : E) (f : C(Delta n,E)) : lin (translate a f)=translate a (lin f) := by
  ext w
  change (∑ i, w i • (f (stdSimplex.vertex (S := ℝ) i) + a)) = (∑ i, w i • f (stdSimplex.vertex (S := ℝ) i)) + a
  simp only [smul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_smul,stdSimplex.sum_eq_one,one_smul]

theorem normal_read_lin {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (A : E →L[ℝ] F) (f : C(Delta n,E)) (w : Delta n) :
    A (lin f w) = ∑ i : Fin (n+1), w i • A (f (stdSimplex.vertex (S := ℝ) i)) := by
  change A (∑ i : Fin (n+1), w i • f (stdSimplex.vertex (S := ℝ) i)) = _
  simp only [map_sum,map_smul]
#print axioms barycentric_map
#print axioms lin_map
#print axioms straight_map
#print axioms timeWeight_map
#print axioms timeWeight_mem_Icc
#print axioms lin_translate
#print axioms normal_read_lin
#print axioms lin_close
#print axioms straight_close
end GSTNativePLInterpolation
