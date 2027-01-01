import GSTNativeActualCapPort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! The true cap transport permits grouping actual permutation-indexed
barycentric simplices by their middle flag. The enumeration and literal
prefix/suffix identification are explicit combinatorial inputs, not
source assumptions. -/
noncomputable section
namespace GSTNativeDualCapFlagGrouping
open CategoryTheory AlgebraicTopology GSTNativeActualCapPort
open GSTNativeSingularDetectorChain GSTNativeFiniteChainCalibration
open scoped BigOperators

def signQ {A:Type*} [Fintype A] [DecidableEq A] (p:Equiv.Perm A) : ℚ :=
  ((Equiv.Perm.sign p : ℤ) : ℚ)

def blockPermutation (a b:ℕ) (p:Equiv.Perm (Fin a))
    (q:Equiv.Perm (Fin b)) : Equiv.Perm (Fin (a+b)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr p q)

/-- Actual finite permutation sign factors through the two independent
ordered blocks and the middle shuffle. -/
theorem sign_block_shuffle (a b:ℕ) (σ:Equiv.Perm (Fin (a+b)))
    (p:Equiv.Perm (Fin a)) (q:Equiv.Perm (Fin b)) :
    signQ (σ * blockPermutation a b p q) =
      signQ σ * signQ p * signQ q := by
  unfold signQ blockPermutation
  rw [Equiv.Perm.sign_mul,Equiv.Perm.sign_permCongr,Equiv.Perm.sign_sumCongr]
  push_cast
  ring

/-- In a fiber with a fixed middle flag, exact signs and literal
front/back ports turn the double permutation sum into a product of
actual signed back-chain evaluation and actual signed front chain. -/
theorem cap_one_flag_fiber (X:TopCat) (k r:ℕ)
    (β:(singularChainsOf X).X r→ₗ[ℚ]ℚ)
    {I J:Type*} [Fintype I] [Fintype J]
    (s:I→J→Simplex X (k+r)) (f:I→Simplex X k) (b:J→Simplex X r)
    (u:I→ℚ) (v:J→ℚ) (t:ℚ)
    (hf:∀ i j,front X k r (s i j)=f i)
    (hb:∀ i j,back X k r (s i j)=b j) :
    capPort X k r β (∑ i,∑ j,(t*u i*v j) • simplexChain X (k+r) (s i j)) =
      t • (β (∑ j,v j • simplexChain X r (b j)) •
        ∑ i,u i • simplexChain X k (f i)) := by
  simp only [map_sum,map_smul,cap_simplex,hf,hb]
  rw [Finset.smul_sum]
  -- regroup the two finite linear sums in the actual target chain module
  simp only [Finset.smul_sum,smul_smul,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  ring

/-- All maximal flags are grouped by a finite middle-face indexing
equivalence with independent prefix and suffix orderings. The sign
factorization is automatic from the explicit middle shuffle. -/
theorem cap_all_flag_fibers (X:TopCat) (k r:ℕ)
    (β:(singularChainsOf X).X r→ₗ[ℚ]ℚ)
    {S:Type*} [Fintype S]
    (σ:S→Equiv.Perm (Fin (k+1+r)))
    (e:S × (Equiv.Perm (Fin (k+1)) × Equiv.Perm (Fin r)) ≃
      Equiv.Perm (Fin (k+1+r)))
    (he:∀ z,e z=σ z.1 * blockPermutation (k+1) r z.2.1 z.2.2)
    (s:Equiv.Perm (Fin (k+1+r))→Simplex X (k+r))
    (f:S→Equiv.Perm (Fin (k+1))→Simplex X k)
    (b:S→Equiv.Perm (Fin r)→Simplex X r)
    (hf:∀ d p q,front X k r (s (e (d,p,q)))=f d p)
    (hb:∀ d p q,back X k r (s (e (d,p,q)))=b d q) :
    capPort X k r β (∑ u,signQ u • simplexChain X (k+r) (s u)) =
      ∑ d,signQ (σ d) •
        (β (∑ q,signQ q • simplexChain X r (b d q)) •
          ∑ p,signQ p • simplexChain X k (f d p)) := by
  classical
  rw [←e.sum_comp (fun u=>signQ u • simplexChain X (k+r) (s u))]
  rw [Fintype.sum_prod_type]
  have hprod (d:S) :
      (∑ z:Equiv.Perm (Fin (k+1)) × Equiv.Perm (Fin r),
        signQ (e (d,z)) • simplexChain X (k+r) (s (e (d,z)))) =
        ∑ p,∑ q,(signQ (σ d)*signQ p*signQ q) •
          simplexChain X (k+r) (s (e (d,p,q))) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    rw [he,sign_block_shuffle]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [hprod]
  exact cap_one_flag_fiber X k r β
    (fun p q=>s (e (d,p,q))) (f d) (b d)
    signQ signQ (signQ (σ d)) (hf d) (hb d)

#print axioms sign_block_shuffle
#print axioms cap_one_flag_fiber
#print axioms cap_all_flag_fibers
end GSTNativeDualCapFlagGrouping
