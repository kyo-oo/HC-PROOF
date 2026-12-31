import GSTNativeLinearAxisChart

/-!
# Native simultaneous equal-degree homogenization

Each actual affine-chart element is represented by one homogeneous polynomial
of any sufficiently large degree. In a finite family the degree can be chosen
uniformly. For fixed affine pencil coefficients the two homogeneous
numerators have the same degree, so the entire pencil is one homogeneous
linear pencil, with exact restriction to the same genuine projective chart.
-/
namespace GSTNativeLinearAxisHomogenization
set_option maxHeartbeats 500000
open MvPolynomial GSTNativeLinearAxisChart
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section
variable {σ K : Type*} [CommRing K]

/-- Pad each actual monomial with a power of the chosen chart coordinate. -/
def homogeneousNumerator (a : MvPolynomial σ K) (N : ℕ) (p : MvPolynomial σ K) :
    MvPolynomial σ K :=
  ∑ s ∈ p.support, monomial s (p.coeff s) * a ^ (N - s.degree)

theorem homogeneousNumerator_homogeneous (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) (N : ℕ) (p : MvPolynomial σ K)
    (hN : p.totalDegree ≤ N) :
    (homogeneousNumerator a N p).IsHomogeneous N := by
  classical
  unfold homogeneousNumerator
  apply IsHomogeneous.sum
  intro s hs
  have hd : s.degree ≤ N := (le_totalDegree hs).trans hN
  have h := (isHomogeneous_monomial (p.coeff s) (n := s.degree) rfl).mul
    (ha.pow (N-s.degree))
  convert h using 1 <;> omega

theorem homogeneousNumerator_chartEval (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) (N : ℕ)
    (p : MvPolynomial σ K) :
    chartEval a ha (homogeneousNumerator a N p) = chartEval a ha p := by
  classical
  unfold homogeneousNumerator
  simp only [map_sum,map_mul,map_pow,chartEval_axis,one_pow,mul_one]
  rw [← map_sum, p.support_sum_monomial_coeff]

theorem homogeneousNumerator_chart (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) (N : ℕ) (p : MvPolynomial σ K)
    (hN : p.totalDegree ≤ N) :
    frac a ha N (homogeneousNumerator a N p) (homogeneousNumerator_homogeneous a ha N p hN) =
      chartEval a ha p := by
  rw [← chartEval_homogeneous, homogeneousNumerator_chartEval]

theorem commonHomogeneousFamily {ι : Type*} [Fintype ι]
    (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) (v : ι → Chart a) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ p : ι → MvPolynomial σ K,
      ∃ hp : ∀ i, (p i).IsHomogeneous N,
      ∀ i, frac a ha N (p i) (hp i) = v i := by
  classical
  choose q hq using fun i => chartEval_surjective a ha (v i)
  let N₀ := Finset.univ.sup (fun i => (q i).totalDegree)
  refine ⟨N₀, ?_⟩
  intro N hN
  have hb : ∀ i, (q i).totalDegree ≤ N := fun i =>
    (Finset.le_sup (f := fun i => (q i).totalDegree) (Finset.mem_univ i)).trans hN
  refine ⟨fun i => homogeneousNumerator a N (q i),
    fun i => homogeneousNumerator_homogeneous a ha N (q i) (hb i), ?_⟩
  intro i
  exact (homogeneousNumerator_chart a ha N (q i) (hb i)).trans (hq i)

theorem commonPencil (a : MvPolynomial σ K) (ha : a.IsHomogeneous 1) (v w : Chart a) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ P Q : MvPolynomial σ K,
      ∃ hP : P.IsHomogeneous N, ∃ hQ : Q.IsHomogeneous N,
        frac a ha N P hP = v ∧ frac a ha N Q hQ = w ∧
        ∀ t : K, ∃ ht : (P + C t * Q).IsHomogeneous N,
          frac a ha N (P + C t * Q) ht = v + chartScalar a t * w := by
  obtain ⟨p,hp⟩ := chartEval_surjective a ha v
  obtain ⟨q,hq⟩ := chartEval_surjective a ha w
  refine ⟨max p.totalDegree q.totalDegree,?_⟩
  intro N hN
  let P := homogeneousNumerator a N p
  let Q := homogeneousNumerator a N q
  have hP : P.IsHomogeneous N := homogeneousNumerator_homogeneous a ha N p
    ((le_max_left _ _).trans hN)
  have hQ : Q.IsHomogeneous N := homogeneousNumerator_homogeneous a ha N q
    ((le_max_right _ _).trans hN)
  have hPv : frac a ha N P hP = v := (homogeneousNumerator_chart a ha N p ((le_max_left _ _).trans hN)).trans hp
  have hQw : frac a ha N Q hQ = w := (homogeneousNumerator_chart a ha N q ((le_max_right _ _).trans hN)).trans hq
  refine ⟨P,Q,hP,hQ,hPv,hQw,?_⟩
  intro t
  have ht : (P + C t * Q).IsHomogeneous N := hP.add (hQ.C_mul t)
  refine ⟨ht,?_⟩
  rw [← chartEval_homogeneous,map_add,map_mul]
  rw [chartEval_homogeneous a ha N P hP,chartEval_homogeneous a ha N Q hQ,hPv,hQw]
  simp [chartEval]

end
end GSTNativeLinearAxisHomogenization
#print axioms GSTNativeLinearAxisHomogenization.commonPencil
