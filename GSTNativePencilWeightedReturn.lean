import GSTNativeScreenedPencilEncoder

/-! A screened pencil returns every integer weighting of its genuine
finite common-grade bank using the same baseline and the same switched
samples, with no extra geometry or perturbation choices. The exact cycle
formula allows arbitrary placement-sensitive reads and exposes the
remaining prescribed-Hodge detector obstruction. -/
noncomputable section
namespace GSTNativePencilWeightedReturn
open AlgebraicGeometry CategoryTheory MvPolynomial
open GSTNativeScreenedPencilEncoder GSTNativePulseCycleAssembly
open scoped BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra Classical.decEq
universe u
variable {K σ : Type u} [Field K] [CharZero K] [Infinite K] [Fintype σ]
variable {X : Scheme.{u}} [X.IsSeparated]
variable {e : X ⟶ Proj (GSTNativeLinearAxisChart.grade (σ:=σ) (K:=K))}
  [IsClosedImmersion e]
variable {f : X ⟶ Spec (.of K)} [Smooth f]
variable {S : Finset X} {c : S → K}

theorem bankCycle_weighted_return (P : PaddedBankPencil e f S c)
    (θ : P.Params) (t₀ : K) (p : ℕ)
    (hgrade : ∀ x ∈ S, Order.coheight x = p)
    (hc : Function.Injective c) (hbase : ∀ b, t₀ ≠ c b)
    (hScreen : P.Screened θ t₀)
    (m : X → ℤ) :
    bankCycle S (fun x => (m x : ℚ)) = ∑ b : S,
      m b • (pulseCycle (P.pulse θ (c b)) S - pulseCycle (P.pulse θ t₀) S) := by
  have hdiff := (P.screened_exact θ t₀ p hgrade hc hbase hScreen).2
  simp_rw [hdiff]
  unfold bankCycle
  rw [← Finset.sum_attach S]
  apply Finset.sum_congr rfl
  intro b hb
  ext x
  change Function.locallyFinsuppWithin.single (b : X) (m b : ℚ) x =
    m b • Function.locallyFinsuppWithin.single (b : X) (1 : ℚ) x
  by_cases h : x = (b : X)
  · subst x
    simp
  · simp [Function.locallyFinsuppWithin.single_apply,h]

theorem no_new_read_from_weights (P : PaddedBankPencil e f S c)
    (θ : P.Params) (t₀ : K) (p : ℕ)
    (hgrade : ∀ x ∈ S, Order.coheight x = p)
    (hc : Function.Injective c) (hbase : ∀ b, t₀ ≠ c b)
    (hScreen : P.Screened θ t₀)
    (q : AlgebraicCycle X ℚ →+ ℚ)
    (hzero : ∀ b : S, q (pulseCycle (P.pulse θ (c b)) S -
      pulseCycle (P.pulse θ t₀) S) = 0)
    (m : X → ℤ) :
    q (bankCycle S (fun x => (m x : ℚ))) = 0 := by
  rw [bankCycle_weighted_return P θ t₀ p hgrade hc hbase hScreen]
  simp only [map_sum,map_zsmul,hzero,zsmul_zero,Finset.sum_const_zero]

theorem one_switch_detects_of_weighted_hit (P : PaddedBankPencil e f S c)
    (θ : P.Params) (t₀ : K) (p : ℕ)
    (hgrade : ∀ x ∈ S, Order.coheight x = p)
    (hc : Function.Injective c) (hbase : ∀ b, t₀ ≠ c b)
    (hScreen : P.Screened θ t₀)
    (q : AlgebraicCycle X ℚ →+ ℚ)
    (m : X → ℤ) (hm : q (bankCycle S (fun x => (m x : ℚ))) ≠ 0) :
    ∃ b : S, q (pulseCycle (P.pulse θ (c b)) S) ≠
      q (pulseCycle (P.pulse θ t₀) S) := by
  by_contra h
  push Not at h
  apply hm
  apply no_new_read_from_weights P θ t₀ p hgrade hc hbase hScreen q
  intro b
  rw [map_sub,h b,sub_self]

#print axioms bankCycle_weighted_return
#print axioms no_new_read_from_weights
#print axioms one_switch_detects_of_weighted_hit
end GSTNativePencilWeightedReturn
