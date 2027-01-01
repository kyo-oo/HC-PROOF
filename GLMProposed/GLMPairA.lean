/-
GLMPairA.lean — GLM-proposed (worker W2-A-BUILD, Wave 2, Pair A).

Arithmetic core of the forced-two cut reduction on the cubic prefix
    F = (x^2 - 1) * y = x^2 * y - y      in the affine ring Q[x, y].
Mathlib only. Every declaration in this file is GLM-proposed: none of them is a statement of
the owner of GSTNativeForcedTwoCutAlgebra.lean, and none of them mentions a scheme, a cycle,
a cohomology group or a divisor class group. The file uses only standard Mathlib lemmas; it
declares no assumption of its own.

Deliberately NOT in this file (see W2-A-build.md):
  * that the component ideals below are cycles on a projective X, and
  * that `cls` (total degree) is the class map to Cl(P^2).
-/
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic

namespace GLMPairA

/-- The affine coordinate ring Q[x, y] of the chart Z ≠ 0 of the projective plane. -/
abbrev P := MvPolynomial (Fin 2) ℚ

/-- GLM-proposed: the forced variable x (the owner's `x 0` at n = 1). -/
noncomputable def x : P := MvPolynomial.X 0

/-- GLM-proposed: the residual variable y. -/
noncomputable def y : P := MvPolynomial.X 1

/-- GLM-proposed: the affine line x = a.  `line 1` and `line (-1)` are the generators of the
two sign ideals of the owner's forced-two algebra at n = 1, a 0 = 1, u 0 = 1/2. -/
noncomputable def line (a : ℚ) : P := x - MvPolynomial.C a

/-- GLM-proposed: the residual component, the line y = 0. -/
noncomputable def residual : P := y

/-- GLM-proposed: the prefix polynomial (a cubic). -/
noncomputable def prefixPoly : P := x ^ 2 * y - y

/-! ### 1. The prefix is the product of the two forced components and the residual -/

/-- GLM-proposed: `line 1 = x - 1`. -/
lemma line_one : line (1 : ℚ) = x - 1 := rfl

/-- GLM-proposed: `line (-1) = x + 1`. -/
lemma line_neg_one : line (-1 : ℚ) = x + 1 := by
  unfold line
  rw [MvPolynomial.C_neg, MvPolynomial.C_1]
  ring

/-- GLM-proposed: the prefix polynomial is forced × forced × residual. -/
theorem prefix_factorization : prefixPoly = line 1 * line (-1) * residual := by
  rw [line_one, line_neg_one]
  unfold prefixPoly residual
  ring

/-- GLM-proposed: the prefix ideal is the product of the three component ideals. -/
theorem prefix_ideal_eq_product :
    Ideal.span {prefixPoly} = Ideal.span {line 1} * Ideal.span {line (-1)} * Ideal.span {residual} := by
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
    prefix_factorization]

/-! ### 2. The two forced components are comaximal; their product is the quad ideal -/

/-- GLM-proposed: the difference of two lines is a constant. -/
lemma line_sub_line (a b : ℚ) : line a - line b = MvPolynomial.C (b - a) := by
  unfold line
  rw [MvPolynomial.C_sub]
  ring

/-- GLM-proposed: two distinct lines x = a and x = b are comaximal in Q[x, y]. -/
theorem lines_coprime {a b : ℚ} (hab : a ≠ b) :
    IsCoprime (Ideal.span {line a}) (Ideal.span {line b}) := by
  have key : MvPolynomial.C (b - a)⁻¹ * (line a - line b) = 1 := by
    rw [line_sub_line, ← MvPolynomial.C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm),
      MvPolynomial.C_1]
  apply Ideal.isCoprime_iff_exists.mpr
  refine ⟨MvPolynomial.C (b - a)⁻¹ * line a, Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩,
    -(MvPolynomial.C (b - a)⁻¹) * line b, Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩, ?_⟩
  linear_combination key

/-- GLM-proposed: the two forced components are comaximal (n = 1 instance of the owner's
`signIdeals_coprime`). -/
theorem forced_coprime : IsCoprime (Ideal.span {line 1}) (Ideal.span {line (-1)}) :=
  lines_coprime (by norm_num)

/-- GLM-proposed: the n = 1 instance of the owner's `split_quadIdeal`,
`⟨x - 1⟩ ∩ ⟨x + 1⟩ = ⟨x^2 - 1⟩`, in the chart ring Q[x, y]. -/
theorem forced_split :
    Ideal.span {line 1} ⊓ Ideal.span {line (-1)} = Ideal.span {x ^ 2 - 1} := by
  have hk : line 1 * line (-1) = x ^ 2 - 1 := by
    rw [line_one, line_neg_one]
    ring
  have h : Ideal.span {line 1} * Ideal.span {line (-1)} = Ideal.span {x ^ 2 - 1} := by
    rw [Ideal.span_singleton_mul_span_singleton, hk]
  rw [← Ideal.mul_eq_inf_of_isCoprime forced_coprime, h]

/-! ### 3. The residual meets both forced components: no comaximality, distinct ideals -/

/-- GLM-proposed: a multiple of a line vanishes at every point of that line. -/
lemma eval_mul_line (c : P) (a : ℚ) (f : Fin 2 → ℚ) (hf : f 0 = a) :
    MvPolynomial.eval f (c * line a) = 0 := by
  unfold line x
  rw [map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, hf, sub_self, mul_zero]

/-- GLM-proposed: a multiple of the residual vanishes at every point of the residual. -/
lemma eval_mul_residual (c : P) (f : Fin 2 → ℚ) (hf : f 1 = 0) :
    MvPolynomial.eval f (c * residual) = 0 := by
  unfold residual y
  rw [map_mul, MvPolynomial.eval_X, hf, mul_zero]

/-- GLM-proposed: evaluation at a point of `q = 0` separates `p` from the ideal `⟨q⟩`. -/
lemma not_mem_of_eval (p q : P) (f : Fin 2 → ℚ) (hq : MvPolynomial.eval f q = 0)
    (hp : MvPolynomial.eval f p ≠ 0) : p ∉ Ideal.span {q} := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  apply hp
  rw [← hc, map_mul, hq, mul_zero]

/-- GLM-proposed: the forced component x = 1 and the residual y = 0 meet at (1, 0), so
their ideals are not comaximal. -/
theorem not_coprime_forced_plus_residual :
    ¬ IsCoprime (Ideal.span {line 1}) (Ideal.span {residual}) := by
  intro hc
  obtain ⟨p, hp, q, hq, hpq⟩ := Ideal.isCoprime_iff_exists.mp hc
  have hp' : MvPolynomial.eval (![1, 0] : Fin 2 → ℚ) p = 0 := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hp
    rw [← hc]
    exact eval_mul_line c 1 ![1, 0] (by simp)
  have hq' : MvPolynomial.eval (![1, 0] : Fin 2 → ℚ) q = 0 := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hq
    rw [← hc]
    exact eval_mul_residual c ![1, 0] (by simp)
  have h := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) hpq
  rw [map_add, hp', hq', map_one] at h
  linarith

/-- GLM-proposed: the forced component x = -1 and the residual y = 0 meet at (-1, 0), so
their ideals are not comaximal. -/
theorem not_coprime_forced_minus_residual :
    ¬ IsCoprime (Ideal.span {line (-1)}) (Ideal.span {residual}) := by
  intro hc
  obtain ⟨p, hp, q, hq, hpq⟩ := Ideal.isCoprime_iff_exists.mp hc
  have hp' : MvPolynomial.eval (![-1, 0] : Fin 2 → ℚ) p = 0 := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hp
    rw [← hc]
    exact eval_mul_line c (-1) ![-1, 0] (by simp)
  have hq' : MvPolynomial.eval (![-1, 0] : Fin 2 → ℚ) q = 0 := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hq
    rw [← hc]
    exact eval_mul_residual c ![-1, 0] (by simp)
  have h := congrArg (MvPolynomial.eval (![-1, 0] : Fin 2 → ℚ)) hpq
  rw [map_add, hp', hq', map_one] at h
  linarith

/-- GLM-proposed: the forced components and the residual are not comaximal, stated as
`I ⊔ J ≠ ⊤`. -/
theorem forced_residual_not_comaximal :
    Ideal.span {line 1} ⊔ Ideal.span {residual} ≠ ⊤ ∧
      Ideal.span {line (-1)} ⊔ Ideal.span {residual} ≠ ⊤ :=
  ⟨fun h => not_coprime_forced_plus_residual (Ideal.isCoprime_iff_sup_eq.mpr h),
   fun h => not_coprime_forced_minus_residual (Ideal.isCoprime_iff_sup_eq.mpr h)⟩

/-- GLM-proposed: evaluation of a line and of the residual. -/
lemma eval_line (a : ℚ) (f : Fin 2 → ℚ) : MvPolynomial.eval f (line a) = f 0 - a := by
  unfold line x
  rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]

/-- GLM-proposed: evaluation of the residual. -/
lemma eval_residual (f : Fin 2 → ℚ) : MvPolynomial.eval f (residual) = f 1 := by
  unfold residual y
  rw [MvPolynomial.eval_X]

/-- GLM-proposed: the three component ideals are pairwise distinct. -/
theorem components_distinct :
    Ideal.span {line 1} ≠ Ideal.span {line (-1)} ∧
      Ideal.span {line 1} ≠ Ideal.span {residual} ∧
      Ideal.span {line (-1)} ≠ Ideal.span {residual} := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hm : line (-1) ∈ Ideal.span {line (-1)} := Ideal.mem_span_singleton_self _
    rw [← h] at hm
    exact not_mem_of_eval (line (-1)) (line 1) (![1, 0] : Fin 2 → ℚ)
      (by rw [eval_line]; simp) (by rw [eval_line]; simp) hm
  · intro h
    have hm : residual ∈ Ideal.span {residual} := Ideal.mem_span_singleton_self _
    rw [← h] at hm
    exact not_mem_of_eval residual (line 1) (![1, 1] : Fin 2 → ℚ)
      (by rw [eval_line]; simp) (by rw [eval_residual]; simp) hm
  · intro h
    have hm : residual ∈ Ideal.span {residual} := Ideal.mem_span_singleton_self _
    rw [← h] at hm
    exact not_mem_of_eval residual (line (-1)) (![-1, 1] : Fin 2 → ℚ)
      (by rw [eval_line]; simp) (by rw [eval_residual]; simp) hm

/-! ### 4. A GLM class model (total degree) and the collapse of the three classes -/

/-- GLM-proposed: the class of the forced component x = 1 is that of a line. -/
lemma line_one_totalDegree : (line (1 : ℚ)).totalDegree = 1 := by
  rw [line_one]
  have h1 : (x - 1).totalDegree ≤ 1 := by
    unfold x
    simpa using MvPolynomial.totalDegree_sub (MvPolynomial.X (0 : Fin 2)) (1 : P)
  have h0 : (x - 1).totalDegree ≠ 0 := by
    intro h
    have h' := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h
    unfold x at h'
    have e1 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → ℚ)) h'
    have e2 := congrArg (MvPolynomial.eval (![2, 0] : Fin 2 → ℚ)) h'
    rw [map_sub, MvPolynomial.eval_X, map_one, MvPolynomial.eval_C] at e1
    rw [map_sub, MvPolynomial.eval_X, map_one, MvPolynomial.eval_C] at e2
    norm_num at e1 e2 <;> linarith
  omega

/-- GLM-proposed: the class of the forced component x = -1 is that of a line. -/
lemma line_neg_one_totalDegree : (line (-1 : ℚ)).totalDegree = 1 := by
  rw [line_neg_one]
  have h1 : (x + 1).totalDegree ≤ 1 := by
    unfold x
    simpa using MvPolynomial.totalDegree_add (MvPolynomial.X (0 : Fin 2)) (1 : P)
  have h0 : (x + 1).totalDegree ≠ 0 := by
    intro h
    have h' := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h
    unfold x at h'
    have e1 := congrArg (MvPolynomial.eval (![0, 0] : Fin 2 → ℚ)) h'
    have e2 := congrArg (MvPolynomial.eval (![2, 0] : Fin 2 → ℚ)) h'
    rw [map_add, MvPolynomial.eval_X, map_one, MvPolynomial.eval_C] at e1
    rw [map_add, MvPolynomial.eval_X, map_one, MvPolynomial.eval_C] at e2
    norm_num at e1 e2 <;> linarith
  omega

/-- GLM-proposed: the class of the residual y = 0 is that of a line. -/
lemma residual_totalDegree : residual.totalDegree = 1 := by
  unfold residual y
  exact MvPolynomial.totalDegree_X _

/-- GLM-proposed: the exponent sum of the monomial x^2 y. -/
lemma sum_x2y : (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1).sum (fun _ e => e) = 3 := by
  rw [Finsupp.sum_single_add_single (0 : Fin 2) 1 2 1 (fun _ e => e) (by decide) (fun _ => rfl)]

/-- GLM-proposed: x^2 y as a single monomial. -/
lemma monomial_x2y : MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X 1
    = MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1) (1 : ℚ) := by
  have h1 : (MvPolynomial.X 1 : P) = MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) 1 := by
    rw [← MvPolynomial.X_pow_eq_monomial (n := 1) (e := 1), pow_one]
  rw [MvPolynomial.X_pow_eq_monomial, h1, MvPolynomial.monomial_mul, one_mul]

/-- GLM-proposed: the total degree of x^2 y is 3. -/
lemma x2y_totalDegree :
    (MvPolynomial.X (0 : Fin 2) ^ 2 * (MvPolynomial.X 1 : P)).totalDegree = 3 := by
  rw [monomial_x2y, MvPolynomial.totalDegree_monomial _ (one_ne_zero), sum_x2y]

/-- GLM-proposed: the prefix has the class of a cubic. -/
theorem prefix_totalDegree : prefixPoly.totalDegree = 3 := by
  have h := MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt
    (p := (MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X 1 : P)) (q := (-(MvPolynomial.X 1) : P))
    (by rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X, x2y_totalDegree]; norm_num)
  rw [x2y_totalDegree] at h
  unfold prefixPoly x y
  rw [sub_eq_add_neg]
  exact h

/-- GLM-proposed model of the class map to Cl(P^2) ≅ Z (degree of the projective closure):
the total degree.  This is a model, not a construction of a class group. -/
def cls (p : P) : ℕ := MvPolynomial.totalDegree p

/-- GLM-proposed: all three components are lines, so all three classes equal 1. -/
theorem cls_components : cls (line 1) = 1 ∧ cls (line (-1)) = 1 ∧ cls residual = 1 :=
  ⟨line_one_totalDegree, line_neg_one_totalDegree, residual_totalDegree⟩

/-- GLM-proposed: the class of the prefix is the sum of the three component classes. -/
theorem cls_prefix : cls prefixPoly = cls (line 1) + cls (line (-1)) + cls residual := by
  have h1 := line_one_totalDegree
  have h2 := line_neg_one_totalDegree
  have h3 := residual_totalDegree
  have h4 := prefix_totalDegree
  unfold cls
  omega

/-- GLM-proposed: the three "competing" classes coincide; they are not independent. -/
theorem cls_coincide : cls (line 1) = cls (line (-1)) ∧ cls (line (-1)) = cls residual := by
  have h1 := line_one_totalDegree
  have h2 := line_neg_one_totalDegree
  have h3 := residual_totalDegree
  unfold cls
  omega

/-! ### 5. Two contrasts -/

/-- GLM-proposed: the n = 2 instance of the owner's residual identity `residual_ideal_eq`
at the two forced nodes 1 and -1: the moments r₀ + r₁ and r₀ - r₁ generate the same ideal
as r₀ and r₁. -/
theorem residual_moment_span (u v : P) : Ideal.span {u + v, u - v} = Ideal.span {u, v} := by
  have hu : u = MvPolynomial.C ((1 : ℚ) / 2) * (u + v)
      + MvPolynomial.C ((1 : ℚ) / 2) * (u - v) := by
    have h1 : MvPolynomial.C ((1 : ℚ) / 2) * (u + v) + MvPolynomial.C ((1 : ℚ) / 2) * (u - v)
        = (MvPolynomial.C ((1 : ℚ) / 2) + MvPolynomial.C ((1 : ℚ) / 2)) * u := by ring
    rw [h1, ← MvPolynomial.C_add, show (1 : ℚ) / 2 + (1 : ℚ) / 2 = 1 by norm_num,
      MvPolynomial.C_1, one_mul]
  have hv : v = MvPolynomial.C ((1 : ℚ) / 2) * (u + v)
      - MvPolynomial.C ((1 : ℚ) / 2) * (u - v) := by
    have h1 : MvPolynomial.C ((1 : ℚ) / 2) * (u + v) - MvPolynomial.C ((1 : ℚ) / 2) * (u - v)
        = (MvPolynomial.C ((1 : ℚ) / 2) + MvPolynomial.C ((1 : ℚ) / 2)) * v := by ring
    rw [h1, ← MvPolynomial.C_add, show (1 : ℚ) / 2 + (1 : ℚ) / 2 = 1 by norm_num,
      MvPolynomial.C_1, one_mul]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact Ideal.mem_span_pair.mpr ⟨1, 1, by ring⟩
    · exact Ideal.mem_span_pair.mpr ⟨1, -1, by ring⟩
  · rw [Ideal.span_le]
    intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact Ideal.mem_span_pair.mpr ⟨MvPolynomial.C ((1 : ℚ) / 2), MvPolynomial.C ((1 : ℚ) / 2),
        by rw [← hu]⟩
    · exact Ideal.mem_span_pair.mpr ⟨MvPolynomial.C ((1 : ℚ) / 2),
        -(MvPolynomial.C ((1 : ℚ) / 2)), by linear_combination -hv⟩

/-- GLM-proposed contrast: if the residual is the parallel line x = 2, all three components
of the cubic (x - 1)(x + 1)(x - 2) are pairwise comaximal. -/
theorem parallel_pairwise_coprime :
    IsCoprime (Ideal.span {line 1}) (Ideal.span {line (-1)}) ∧
      IsCoprime (Ideal.span {line 1}) (Ideal.span {line 2}) ∧
      IsCoprime (Ideal.span {line (-1)}) (Ideal.span {line 2}) :=
  ⟨lines_coprime (by norm_num), lines_coprime (by norm_num), lines_coprime (by norm_num)⟩

end GLMPairA
