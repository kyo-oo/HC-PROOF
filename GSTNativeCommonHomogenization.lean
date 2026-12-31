import GSTNativeProjectiveChartGeneration

/-!
# Native simultaneous equal-degree homogenization

Each actual affine-chart element is represented by one homogeneous polynomial
of any sufficiently large degree. In a finite family the degree can be chosen
uniformly. For fixed affine pencil coefficients the two homogeneous
numerators have the same degree, so the entire pencil is one homogeneous
linear pencil, with exact restriction to the same genuine projective chart.
-/
namespace GSTNativeCommonHomogenization
set_option maxHeartbeats 500000
open MvPolynomial GSTNativeProjectiveJetPadding GSTNativeProjectiveChartGeneration
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section
variable {σ K : Type*} [CommRing K]

/-- Pad each actual monomial with a power of the chosen chart coordinate. -/
def homogeneousNumerator (a : σ) (N : ℕ) (p : MvPolynomial σ K) :
    MvPolynomial σ K :=
  ∑ s ∈ p.support, monomial s (p.coeff s) * X a ^ (N - s.degree)

theorem homogeneousNumerator_homogeneous (a : σ) (N : ℕ) (p : MvPolynomial σ K)
    (hN : p.totalDegree ≤ N) :
    (homogeneousNumerator a N p).IsHomogeneous N := by
  classical
  unfold homogeneousNumerator
  apply IsHomogeneous.sum
  intro s hs
  have hd : s.degree ≤ N := (le_totalDegree hs).trans hN
  have h := (isHomogeneous_monomial (p.coeff s) (n := s.degree) rfl).mul
    (isHomogeneous_X_pow (R := K) a (N-s.degree))
  convert h using 1 <;> omega

theorem chartEval_axis (a : σ) : chartEval (K:=K) a (X a) = 1 := by
  apply HomogeneousLocalization.val_injective
  rw [chartEval_homogeneous a 1 (X a) (isHomogeneous_X K a),frac_val,pow_one]
  rw [HomogeneousLocalization.val_one]
  exact IsLocalization.Away.mul_invSelf (S := Loc (K:=K) a) (X a : MvPolynomial σ K)

theorem homogeneousNumerator_chartEval (a : σ) (N : ℕ)
    (p : MvPolynomial σ K) :
    chartEval a (homogeneousNumerator a N p) = chartEval a p := by
  classical
  unfold homogeneousNumerator
  simp only [map_sum,map_mul,map_pow,chartEval_axis,one_pow,mul_one]
  rw [← map_sum, p.support_sum_monomial_coeff]

theorem homogeneousNumerator_chart (a : σ) (N : ℕ) (p : MvPolynomial σ K)
    (hN : p.totalDegree ≤ N) :
    frac a N (homogeneousNumerator a N p) (homogeneousNumerator_homogeneous a N p hN) =
      chartEval a p := by
  rw [← chartEval_homogeneous, homogeneousNumerator_chartEval]

theorem commonHomogeneousFamily {ι : Type*} [Fintype ι]
    (a : σ) (v : ι → Chart (K:=K) a) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ p : ι → MvPolynomial σ K,
      ∃ hp : ∀ i, (p i).IsHomogeneous N,
      ∀ i, frac a N (p i) (hp i) = v i := by
  classical
  choose q hq using fun i => chartEval_surjective a (v i)
  let N₀ := Finset.univ.sup (fun i => (q i).totalDegree)
  refine ⟨N₀, ?_⟩
  intro N hN
  have hb : ∀ i, (q i).totalDegree ≤ N := fun i =>
    (Finset.le_sup (f := fun i => (q i).totalDegree) (Finset.mem_univ i)).trans hN
  refine ⟨fun i => homogeneousNumerator a N (q i),
    fun i => homogeneousNumerator_homogeneous a N (q i) (hb i), ?_⟩
  intro i
  exact (homogeneousNumerator_chart a N (q i) (hb i)).trans (hq i)

theorem commonPencil (a : σ) (v w : Chart (K:=K) a) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ P Q : MvPolynomial σ K,
      ∃ hP : P.IsHomogeneous N, ∃ hQ : Q.IsHomogeneous N,
        frac a N P hP = v ∧ frac a N Q hQ = w ∧
        ∀ t : K, ∃ ht : (P + C t * Q).IsHomogeneous N,
          frac a N (P + C t * Q) ht = v + chartScalar a t * w := by
  obtain ⟨p,hp⟩ := chartEval_surjective a v
  obtain ⟨q,hq⟩ := chartEval_surjective a w
  refine ⟨max p.totalDegree q.totalDegree,?_⟩
  intro N hN
  let P := homogeneousNumerator a N p
  let Q := homogeneousNumerator a N q
  have hP : P.IsHomogeneous N := homogeneousNumerator_homogeneous a N p
    ((le_max_left _ _).trans hN)
  have hQ : Q.IsHomogeneous N := homogeneousNumerator_homogeneous a N q
    ((le_max_right _ _).trans hN)
  have hPv : frac a N P hP = v := (homogeneousNumerator_chart a N p ((le_max_left _ _).trans hN)).trans hp
  have hQw : frac a N Q hQ = w := (homogeneousNumerator_chart a N q ((le_max_right _ _).trans hN)).trans hq
  refine ⟨P,Q,hP,hQ,hPv,hQw,?_⟩
  intro t
  have ht : (P + C t * Q).IsHomogeneous N := hP.add (hQ.C_mul t)
  refine ⟨ht,?_⟩
  rw [← chartEval_homogeneous,map_add,map_mul]
  rw [chartEval_homogeneous a N P hP,chartEval_homogeneous a N Q hQ,hPv,hQw]
  simp [chartEval]

end
end GSTNativeCommonHomogenization
#print axioms GSTNativeCommonHomogenization.commonPencil
