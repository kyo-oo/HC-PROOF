import GSTNativeActualBarycentricPorts
import GSTNativeMiddleFlagEnumeration

/-! Literal actual barycentric cap formula grouped by the exhaustive
middle-subset bank. No port identification is assumed: it is supplied
by true affine barycenter and ordinal restriction lemmas. The ambient
oriented fundamental class, global dual-block filtration comparison
and Hodge type remain independent. -/
noncomputable section
namespace GSTNativeActualBarycentricCapFormula
open CategoryTheory AlgebraicTopology
open GSTNativeActualCapPort GSTNativeFiniteChainCalibration GSTNativeSingularDetectorChain
open GSTNativeActualBarycentricPorts GSTNativeMiddleFlagEnumeration GSTNativeDualCapFlagGrouping
open scoped BigOperators

theorem actual_barycentric_cap_middle (X:TopCat.{0}) (k r:ℕ)
    (β:(singularChainsOf X).X r→ₗ[ℚ]ℚ) (s:Simplex X (k+r)) :
    capPort X k r β
      (∑ u:Equiv.Perm (Fin (k+r+1)), signQ u •
        simplexChain X (k+r) (actualFlag X (k+r) u s)) =
      ∑ d:MiddleBank (k+1) r,signQ (middleRep (k+1) r d) •
        (β (∑ q:Equiv.Perm (Fin r), signQ q • simplexChain X r
          (back X k r (actualFlag X (k+r) (flagPerm k r (middleRep (k+1) r d) 1 q) s))) •
          ∑ p:Equiv.Perm (Fin (k+1)), signQ p • simplexChain X k
            (front X k r (actualFlag X (k+r) (flagPerm k r (middleRep (k+1) r d) p 1) s))) := by
  classical
  let e := (finCongr (by omega : k+1+r=k+r+1)).permCongr
  let sf : Equiv.Perm (Fin (k+1+r))→Simplex X (k+r) :=
    fun u=>actualFlag X (k+r) (e u) s
  let f : MiddleBank (k+1) r→Equiv.Perm (Fin (k+1))→Simplex X k :=
    fun d p=>front X k r (actualFlag X (k+r) (flagPerm k r (middleRep (k+1) r d) p 1) s)
  let b : MiddleBank (k+1) r→Equiv.Perm (Fin r)→Simplex X r :=
    fun d q=>back X k r (actualFlag X (k+r) (flagPerm k r (middleRep (k+1) r d) 1 q) s)
  have hf (d:MiddleBank (k+1) r) (p:Equiv.Perm (Fin (k+1))) (q:Equiv.Perm (Fin r)) :
      front X k r (sf (middleRep (k+1) r d * GSTNativeDualCapFlagGrouping.blockPermutation (k+1) r p q))=f d p := by
    exact front_flag_independent X k r (middleRep (k+1) r d) p q 1 s
  have hb (d:MiddleBank (k+1) r) (p:Equiv.Perm (Fin (k+1))) (q:Equiv.Perm (Fin r)) :
      back X k r (sf (middleRep (k+1) r d * GSTNativeDualCapFlagGrouping.blockPermutation (k+1) r p q))=b d q := by
    exact back_flag_independent X k r (middleRep (k+1) r d) p 1 q s
  have h:=cap_actual_middle_fibers X k r β sf f b hf hb
  rw [←e.sum_comp (fun u=>signQ u • simplexChain X (k+r) (actualFlag X (k+r) u s))]
  have hsign (u:Equiv.Perm (Fin (k+1+r))):signQ (e u)=signQ u := by
    simp [signQ,e,Equiv.Perm.sign_permCongr]
  simp only [hsign]
  exact h

#print axioms actual_barycentric_cap_middle
end GSTNativeActualBarycentricCapFormula
