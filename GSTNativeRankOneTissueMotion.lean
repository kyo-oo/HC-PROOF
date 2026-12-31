import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact Euclidean coordinate minors of genuine real rank-one tissue motion.

In the original local product chart with real coordinates (x,y,u,v), an
actual graph has tangent vectors (1,0,u_x,v_x), (0,1,u_y,v_y).  A real
normal displacement keeps v fixed and adds g to u.  Its actual prism
has third tangent vector (0,0,g,0).  Derivatives of g cancel from every
3-minor, even when they are unbounded.  The metric-density comparison
and integration on a chosen actual chart are separate analytic receipts. -/
namespace GSTNativeRankOneTissueMotion

def det3 (a b c d e f g h i : ℝ) : ℝ :=
  a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

/-- The four signed 3-minors of the actual rank-one displacement prism. -/
theorem prism_minor_012 (ux uy vx vy g gx gy t : ℝ) :
    det3 1 0 0 0 1 0 (ux+t*gx) (uy+t*gy) g = g := by
  unfold det3; ring

theorem prism_minor_013 (ux uy vx vy g gx gy t : ℝ) :
    det3 1 0 0 0 1 0 vx vy 0 = 0 := by
  unfold det3; ring

theorem prism_minor_023 (ux uy vx vy g gx gy t : ℝ) :
    det3 1 0 0 (ux+t*gx) (uy+t*gy) g vx vy 0 = -g*vy := by
  unfold det3; ring

theorem prism_minor_123 (ux uy vx vy g gx gy t : ℝ) :
    det3 0 1 0 (ux+t*gx) (uy+t*gy) g vx vy 0 = g*vx := by
  unfold det3; ring

/-- Actual squared Euclidean 3-Jacobian: all displacement derivatives
have canceled. The signed motion can have enormous slope yet its prism
mass is proportional to the displacement supported on a small region. -/
theorem prism_squared_jacobian (ux uy vx vy g gx gy t : ℝ) :
    (det3 1 0 0 0 1 0 (ux+t*gx) (uy+t*gy) g)^2 +
    (det3 1 0 0 0 1 0 vx vy 0)^2 +
    (det3 1 0 0 (ux+t*gx) (uy+t*gy) g vx vy 0)^2 +
    (det3 0 1 0 (ux+t*gx) (uy+t*gy) g vx vy 0)^2 =
    g^2 * (1 + vx^2 + vy^2) := by
  unfold det3; ring

/-- A derivative-free prism bound using only a uniform bound on the
unchanged imaginary coordinate's two first derivatives. -/
theorem prism_uniform_squared_bound (ux uy vx vy g gx gy t M : ℝ)
    (hx : vx^2 ≤ M^2) (hy : vy^2 ≤ M^2) :
    (det3 1 0 0 0 1 0 (ux+t*gx) (uy+t*gy) g)^2 +
    (det3 1 0 0 0 1 0 vx vy 0)^2 +
    (det3 1 0 0 (ux+t*gx) (uy+t*gy) g vx vy 0)^2 +
    (det3 0 1 0 (ux+t*gx) (uy+t*gy) g vx vy 0)^2 ≤
    g^2 * (1 + 2*M^2) := by
  rw [prism_squared_jacobian]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg g)
  linarith

/-- The 2-minor in the two actual normal coordinates changes by
a linear expression, not a product of the potentially large derivatives
of the real displacement. -/
theorem graph_normal_minor_change (ux uy vx vy gx gy t : ℝ) :
    ((ux+t*gx)*vy - (uy+t*gy)*vx) - (ux*vy-uy*vx) =
      t*(gx*vy-gy*vx) := by ring

/-- Exact Lagrange identity for the change of the squared minor vector.
The rightmost dot-square is the independent nonnegative reserve. -/
theorem graph_minor_energy_identity (ux uy vx vy gx gy t : ℝ) :
    ((ux+t*gx)-ux)^2 + ((uy+t*gy)-uy)^2 +
      (((ux+t*gx)*vy-(uy+t*gy)*vx)-(ux*vy-uy*vx))^2 +
      (t*(gx*vx+gy*vy))^2 =
      t^2*(gx^2+gy^2)*(1+vx^2+vy^2) := by ring

/-- Quantitative norm-square bound on the variation of the graph's
actual 2-minor vector. -/
theorem graph_minor_energy_bound (ux uy vx vy gx gy t : ℝ) :
    ((ux+t*gx)-ux)^2 + ((uy+t*gy)-uy)^2 +
      (((ux+t*gx)*vy-(uy+t*gy)*vx)-(ux*vy-uy*vx))^2 ≤
      t^2*(gx^2+gy^2)*(1+vx^2+vy^2) := by
  have h := graph_minor_energy_identity ux uy vx vy gx gy t
  linarith [sq_nonneg (t*(gx*vx+gy*vy))]

/-- The two opposite transverse contacts in the genuine local graph
u=x²-d², v=y have equal and opposite local determinant reads. -/
theorem opposite_contacts (d : ℝ) (hd : 0 < d) :
    0 < 2*d ∧ 2*(-d) < 0 ∧ 2*d+2*(-d)=0 := by
  refine ⟨by linarith, by linarith, by ring⟩

/-- At y=0 the real strip displacement eliminates both model zeros.
This is independent of its large boundary derivatives. -/
theorem strip_midline_positive (x d : ℝ) (hd : 0 < d) :
    0 < (x^2-d^2)+2*d^2 := by
  nlinarith [sq_nonneg x, sq_pos_of_pos hd]

#print axioms prism_squared_jacobian
#print axioms prism_uniform_squared_bound
#print axioms graph_minor_energy_identity
#print axioms graph_minor_energy_bound
#print axioms opposite_contacts
#print axioms strip_midline_positive

end GSTNativeRankOneTissueMotion
