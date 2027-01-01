import GSTNativeActualCapPort
import GSTNativeDualFlagBlockSets
import HamSandwich.SphereOddDegree.AlgebraicTopology.AffineBarycentricSubdivision
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

noncomputable section
namespace GSTNativeActualBarycentricPorts
open CategoryTheory AlgebraicTopology Simplicial
open GSTNativeActualCapPort GSTNativeFiniteChainCalibration
open SphereOddDegree.AffineBarycentricSubdivision
open scoped BigOperators

theorem prefix_barycenter_coord (n : ℕ) (π : Equiv.Perm (Fin (n+1)))
    (k j : Fin (n+1)) :
    prefixBarycenter n π k j =
      if j ∈ Set.range (prefixVertex n π k) then ((k.val+1 : ℕ):ℝ)⁻¹ else 0 := by
  classical
  simp only [prefixBarycenter, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  by_cases hj : j ∈ Set.range (prefixVertex n π k)
  · obtain ⟨i,hi⟩ := hj
    have hs : Finset.univ.filter (fun x => prefixVertex n π k x = j) = {i} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hx
        apply Fin.ext
        exact congrArg (fun y : Fin (n+1) => y.val) (π.injective (hx.trans hi.symm))
      · rintro rfl
        exact hi
    rw [hs, Finset.sum_singleton, if_pos ⟨i,hi⟩]
    change (stdSimplex.barycenter (X := Fin (k.val+1)) (𝕜 := ℝ)).val i = _
    rw [stdSimplex.barycenter_apply, Fintype.card_fin]
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    exfalso
    exact hj ⟨i,(Finset.mem_filter.mp hi).2⟩

theorem prefix_barycenter_of_range (n : ℕ) (π τ : Equiv.Perm (Fin (n+1)))
    (k : Fin (n+1))
    (h : Set.range (prefixVertex n π k) = Set.range (prefixVertex n τ k)) :
    prefixBarycenter n π k = prefixBarycenter n τ k := by
  apply stdSimplex.ext
  funext j
  rw [prefix_barycenter_coord, prefix_barycenter_coord]
  simp only [h]

theorem affine_port_coord (n m : ℕ) (π : Equiv.Perm (Fin (n+1)))
    (g : Fin (m+1) → Fin (n+1)) (x : Delta m) (j : Fin (n+1)) :
    affineSubdivMap n π (stdSimplex.map g x) j =
      ∑ i : Fin (m+1), x i * prefixBarycenter n π (g i) j := by
  classical
  rw [affineSubdivMap_apply]
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ g (fun i => x i * prefixBarycenter n π (g i) j)]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem affine_port_of_ranges (n m : ℕ) (π τ : Equiv.Perm (Fin (n+1)))
    (g : Fin (m+1) → Fin (n+1))
    (h : ∀ i, Set.range (prefixVertex n π (g i)) =
        Set.range (prefixVertex n τ (g i))) (x : Delta m) :
    affineSubdivMap n π (stdSimplex.map g x) =
      affineSubdivMap n τ (stdSimplex.map g x) := by
  apply stdSimplex.ext
  funext j
  rw [affine_port_coord, affine_port_coord]
  apply Finset.sum_congr rfl
  intro i hi
  rw [prefix_barycenter_of_range n π τ (g i) (h i)]

theorem continuous_actual_affine (n : ℕ) (π : Equiv.Perm (Fin (n+1))) :
    Continuous (affineSubdivMap n π) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  unfold affineSubdivMapFun
  apply continuous_finset_sum
  intro k hk
  exact (((continuous_apply k).comp continuous_subtype_val).mul continuous_const)

def actualFlag (X : TopCat.{0}) (n : ℕ) (π : Equiv.Perm (Fin (n+1)))
    (s : Simplex X n) : Simplex X n :=
  (X.toSSetObjEquiv _).symm ((X.toSSetObjEquiv _ s).comp
    ⟨affineSubdivMap n π, continuous_actual_affine n π⟩)

theorem actualFlag_port_of_ranges (X : TopCat.{0}) (n m : ℕ)
    (π τ : Equiv.Perm (Fin (n+1))) (s : Simplex X n)
    (g : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (h : ∀ i : Fin (m+1), Set.range (prefixVertex n π (g i)) =
        Set.range (prefixVertex n τ (g i))) :
    (TopCat.toSSet.obj X).map g.op (actualFlag X n π s) =
      (TopCat.toSSet.obj X).map g.op (actualFlag X n τ s) := by
  unfold actualFlag
  rw [TopCat.toSSetObjEquiv_symm_naturality, TopCat.toSSetObjEquiv_symm_naturality]
  congr 1
  ext x
  change (X.toSSetObjEquiv _ s) (affineSubdivMap n π (stdSimplex.map g x)) =
    (X.toSSetObjEquiv _ s) (affineSubdivMap n τ (stdSimplex.map g x))
  rw [affine_port_of_ranges n m π τ g h x]


open GSTNativeDualFlagBlockSets

def flagPerm (k r:ℕ) (σ:Equiv.Perm (Fin (k+1+r)))
    (p:Equiv.Perm (Fin (k+1))) (q:Equiv.Perm (Fin r)) : Equiv.Perm (Fin (k+r+1)) :=
  (finCongr (by omega : k+1+r=k+r+1)).permCongr
    (σ * blockPermutation (k+1) r p q)

theorem flagPerm_first (k r:ℕ) (σ:Equiv.Perm (Fin (k+1+r)))
    (p:Equiv.Perm (Fin (k+1))) (q:Equiv.Perm (Fin r)) (i:Fin (k+1)) :
    flagPerm k r σ p q ⟨i.val,by omega⟩ =
      Fin.cast (by omega) (σ (Fin.castAdd r (p i))) := by
  unfold flagPerm
  have h := block_apply_left (k+1) r σ p q i
  change Fin.cast (by omega : k+1+r=k+r+1)
      ((σ * blockPermutation (k+1) r p q) (Fin.castAdd r i)) = _
  rw [h]

theorem flagPerm_tail (k r:ℕ) (σ:Equiv.Perm (Fin (k+1+r)))
    (p:Equiv.Perm (Fin (k+1))) (q:Equiv.Perm (Fin r)) (i:Fin r) :
    flagPerm k r σ p q ⟨k+1+i.val,by omega⟩ =
      Fin.cast (by omega) (σ (Fin.natAdd (k+1) (q i))) := by
  unfold flagPerm
  have h := block_apply_right (k+1) r σ p q i
  change Fin.cast (by omega : k+1+r=k+r+1)
      ((σ * blockPermutation (k+1) r p q) (Fin.natAdd (k+1) i)) = _
  rw [h]

theorem front_flag_independent (X:TopCat.{0}) (k r:ℕ)
    (σ:Equiv.Perm (Fin (k+1+r))) (p:Equiv.Perm (Fin (k+1)))
    (q q':Equiv.Perm (Fin r)) (s:Simplex X (k+r)) :
    front X k r (actualFlag X (k+r) (flagPerm k r σ p q) s) =
    front X k r (actualFlag X (k+r) (flagPerm k r σ p q') s) := by
  apply actualFlag_port_of_ranges
  intro i
  congr 1
  funext j
  let l : Fin (k+1) := ⟨j.val,by
    have hj:=j.isLt
    change j.val < i.val+1 at hj
    omega⟩
  change flagPerm k r σ p q ⟨l.val,by omega⟩ =
    flagPerm k r σ p q' ⟨l.val,by omega⟩
  rw [flagPerm_first,flagPerm_first]

theorem back_prefix_range_independent (k r:ℕ)
    (σ:Equiv.Perm (Fin (k+1+r))) (p p':Equiv.Perm (Fin (k+1)))
    (q:Equiv.Perm (Fin r)) (i:Fin (r+1)) :
    Set.range (prefixVertex (k+r) (flagPerm k r σ p q) ⟨k+i.val,by omega⟩) =
    Set.range (prefixVertex (k+r) (flagPerm k r σ p' q) ⟨k+i.val,by omega⟩) := by
  suffices h : ∀ (u v:Equiv.Perm (Fin (k+1))),
      Set.range (prefixVertex (k+r) (flagPerm k r σ u q) ⟨k+i.val,by omega⟩) ⊆
        Set.range (prefixVertex (k+r) (flagPerm k r σ v q) ⟨k+i.val,by omega⟩) by
    exact Set.Subset.antisymm (h p p') (h p' p)
  intro u v x hx
  obtain ⟨j,rfl⟩:=hx
  have hj:j.val<k+i.val+1:=j.isLt
  by_cases hjk:j.val<k+1
  · let l:Fin (k+1):=⟨j.val,hjk⟩
    let l':Fin (k+1):=v.symm (u l)
    refine ⟨⟨l'.val,by change l'.val < k+i.val+1; have hl' := l'.isLt; omega⟩,?_⟩
    change flagPerm k r σ v q ⟨l'.val,by omega⟩ =
      flagPerm k r σ u q ⟨l.val,by omega⟩
    rw [flagPerm_first,flagPerm_first]
    simp [l']
  · let l:Fin r := ⟨j.val-(k+1),by omega⟩
    refine ⟨j,?_⟩
    change flagPerm k r σ v q ⟨j.val,by omega⟩ =
      flagPerm k r σ u q ⟨j.val,by omega⟩
    have he : (⟨j.val,by omega⟩:Fin (k+r+1)) = ⟨k+1+l.val,by omega⟩:=by
      apply Fin.ext
      dsimp [l]
      omega
    rw [he,flagPerm_tail,flagPerm_tail]

theorem back_flag_independent (X:TopCat.{0}) (k r:ℕ)
    (σ:Equiv.Perm (Fin (k+1+r))) (p p':Equiv.Perm (Fin (k+1)))
    (q:Equiv.Perm (Fin r)) (s:Simplex X (k+r)) :
    back X k r (actualFlag X (k+r) (flagPerm k r σ p q) s) =
    back X k r (actualFlag X (k+r) (flagPerm k r σ p' q) s) := by
  apply actualFlag_port_of_ranges
  intro i
  exact back_prefix_range_independent k r σ p p' q i

#print axioms actualFlag_port_of_ranges
#print axioms front_flag_independent
#print axioms back_flag_independent
end GSTNativeActualBarycentricPorts
