import GSTNativeActualCapBoundaryBasis
noncomputable section
namespace GSTNativeActualCapDifferential
open CategoryTheory AlgebraicTopology Simplicial
open GSTNativeSingularDetectorChain GSTNativeFiniteChainCalibration GSTNativeActualCapPort GSTNativeActualCapBoundaryBasis
open scoped BigOperators

def segPort (n l b : ℕ) (h : b+l ≤ n) : SimplexCategory.mk l ⟶ SimplexCategory.mk n :=
  SimplexCategory.mkHom
    { toFun := fun j => ⟨b+j.val,by omega⟩
      monotone' := fun a z haz => Nat.add_le_add_left haz b }

theorem face_before (n l b : ℕ) (h : b+l ≤ n)
    (i : Fin (n+2)) (hi : i.val ≤ b) :
    segPort n l b h ≫ SimplexCategory.δ i = segPort (n+1) l (b+1) (by omega) := by
  apply SimplexCategory.Hom.ext
  ext j
  change Fin (l+1) at j
  change (i.succAbove ⟨b+j.val,by omega⟩).val = b+1+j.val
  rw [Fin.succAbove_of_le_castSucc]
  · simp; omega
  · change i.val ≤ b+j.val
    omega

theorem face_after (n l b : ℕ) (h : b+l ≤ n)
    (i : Fin (n+2)) (hi : b+l < i.val) :
    segPort n l b h ≫ SimplexCategory.δ i = segPort (n+1) l b (by omega) := by
  apply SimplexCategory.Hom.ext
  ext j
  change Fin (l+1) at j
  change (i.succAbove ⟨b+j.val,by omega⟩).val = b+j.val
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · change b+j.val < i.val
    omega

theorem face_inside (n l b : ℕ) (h : b+l ≤ n)
    (i : Fin (n+2)) (j : Fin (l+2)) (hij : i.val = b+j.val) :
    segPort n l b h ≫ SimplexCategory.δ i =
      SimplexCategory.δ j ≫ segPort (n+1) (l+1) b (by omega) := by
  apply SimplexCategory.Hom.ext
  ext t
  change Fin (l+1) at t
  change (i.succAbove ⟨b+t.val,by omega⟩).val = b+(j.succAbove t).val
  by_cases ht : t.val < j.val
  · rw [Fin.succAbove_of_castSucc_lt, Fin.succAbove_of_castSucc_lt]
    · rfl
    · exact ht
    · change b+t.val < i.val
      omega
  · rw [Fin.succAbove_of_le_castSucc, Fin.succAbove_of_le_castSucc]
    · simp; omega
    · change j.val ≤ t.val
      omega
    · change i.val ≤ b+t.val
      omega


def portRead (X : TopCat) {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (s : Simplex X n) : Simplex X m :=
  (TopCat.toSSet.obj X).map f.op s

theorem portRead_comp (X : TopCat) {l m n : ℕ}
    (f : SimplexCategory.mk l ⟶ SimplexCategory.mk m)
    (g : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (s : Simplex X n) :
    portRead X (f ≫ g) s = portRead X f (portRead X g s) := by
  unfold portRead
  change _root_.CategoryTheory.ConcreteCategory.hom ((TopCat.toSSet.obj X).map (g.op ≫ f.op)) s = _
  rw [Functor.map_comp]
  rfl

def segment (X : TopCat) (n l b : ℕ) (h : b+l ≤ n) (s : Simplex X n) : Simplex X l :=
  portRead X (segPort n l b h) s

theorem segment_face_before (X : TopCat) (n l b : ℕ) (h : b+l ≤ n)
    (i : Fin (n+2)) (hi : i.val ≤ b) (s : Simplex X (n+1)) :
    segment X n l b h (actualFace X n i s) = segment X (n+1) l (b+1) (by omega) s := by
  change portRead X (segPort n l b h) (portRead X (SimplexCategory.δ i) s) = _
  rw [← portRead_comp, face_before n l b h i hi]
  rfl

theorem segment_face_after (X : TopCat) (n l b : ℕ) (h : b+l ≤ n)
    (i : Fin (n+2)) (hi : b+l < i.val) (s : Simplex X (n+1)) :
    segment X n l b h (actualFace X n i s) = segment X (n+1) l b (by omega) s := by
  change portRead X (segPort n l b h) (portRead X (SimplexCategory.δ i) s) = _
  rw [← portRead_comp, face_after n l b h i hi]
  rfl

theorem segment_face_inside (X : TopCat) (n l b : ℕ) (h : b+l ≤ n)
    (i : Fin (n+2)) (j : Fin (l+2)) (hij : i.val = b+j.val) (s : Simplex X (n+1)) :
    segment X n l b h (actualFace X n i s) =
      actualFace X l j (segment X (n+1) (l+1) b (by omega) s) := by
  change portRead X (segPort n l b h) (portRead X (SimplexCategory.δ i) s) =
    portRead X (SimplexCategory.δ j) (portRead X (segPort (n+1) (l+1) b (by omega)) s)
  rw [← portRead_comp, ← portRead_comp, face_inside n l b h i j hij]

theorem segment_last (X : TopCat) (n l b : ℕ) (h : b+l+1 ≤ n)
    (s : Simplex X n) :
    actualFace X l (Fin.last (l+1)) (segment X n (l+1) b (by omega) s) =
      segment X n l b (by omega) s := by
  change portRead X (SimplexCategory.δ (Fin.last (l+1))) (portRead X (segPort n (l+1) b (by omega)) s) = _
  rw [← portRead_comp]
  have hh : SimplexCategory.δ (Fin.last (l+1)) ≫ segPort n (l+1) b (by omega) =
      segPort n l b (by omega) := by
    apply SimplexCategory.Hom.ext
    ext j
    change b+(Fin.succAbove (Fin.last (l+1)) j).val = b+j.val
    rw [Fin.succAbove_last]
    rfl
  rw [hh]
  rfl

theorem segment_zero (X : TopCat) (n l b : ℕ) (h : b+l+1 ≤ n)
    (s : Simplex X n) :
    actualFace X l (0 : Fin (l+2)) (segment X n (l+1) b (by omega) s) =
      segment X n l (b+1) (by omega) s := by
  change portRead X (SimplexCategory.δ (0 : Fin (l+2))) (portRead X (segPort n (l+1) b (by omega)) s) = _
  rw [← portRead_comp]
  have hh : SimplexCategory.δ (0 : Fin (l+2)) ≫ segPort n (l+1) b (by omega) =
      segPort n l (b+1) (by omega) := by
    apply SimplexCategory.Hom.ext
    ext j
    change b+(Fin.succAbove (0 : Fin (l+2)) j).val = b+1+j.val
    rw [Fin.succAbove_zero]
    simp; omega
  rw [hh]
  rfl


def capGen (X : TopCat) (n k r : ℕ) (h : k+r ≤ n)
    (β : (singularChainsOf X).X r →ₗ[ℚ] ℚ) :
    (singularChainsOf X).X n →ₗ[ℚ] (singularChainsOf X).X k :=
  (Finsupp.linearCombination ℚ (fun s : Simplex X n =>
    β (simplexChain X r (segment X n r k h s)) •
      simplexChain X k (segment X n k 0 (by omega) s))).comp
      (simplexCoproductIso X n).toLinearEquiv.symm.toLinearMap

theorem capGen_basis (X : TopCat) (n k r : ℕ) (h : k+r ≤ n)
    (β : (singularChainsOf X).X r →ₗ[ℚ] ℚ) (s : Simplex X n) :
    capGen X n k r h β (simplexChain X n s) =
      β (simplexChain X r (segment X n r k h s)) •
      simplexChain X k (segment X n k 0 (by omega) s) := by
  change Finsupp.linearCombination ℚ _
    ((simplexCoproductIso X n).toLinearEquiv.symm
      ((simplexCoproductIso X n).toLinearEquiv (Finsupp.single s 1))) = _
  rw [LinearEquiv.symm_apply_apply]
  simp

theorem segment_front (X : TopCat) (k r : ℕ) (s : Simplex X (k+r)) :
    segment X (k+r) k 0 (by omega) s = front X k r s := by
  have h : segPort (k+r) k 0 (by omega) = frontPort k r := by
    apply SimplexCategory.Hom.ext
    ext j
    change 0+j.val = j.val
    omega
  unfold segment portRead front
  rw [h]

theorem segment_back (X : TopCat) (k r : ℕ) (s : Simplex X (k+r)) :
    segment X (k+r) r k (by omega) s = back X k r s := rfl

theorem capGen_eq_capPort (X : TopCat) (k r : ℕ)
    (β : (singularChainsOf X).X r →ₗ[ℚ] ℚ) :
    capGen X (k+r) k r le_rfl β = capPort X k r β := by
  apply LinearMap.ext
  intro z
  obtain ⟨a,ha⟩ := chain_expansion X (k+r) z
  rw [ha]
  simp only [map_sum,map_smul,capGen_basis, cap_simplex,segment_front,segment_back]

theorem partition_sum {M : Type*} [AddCommMonoid M] (n a b : ℕ)
    (h : n = a+b) (f : Fin n → M) :
    (∑ i, f i) = (∑ i : Fin a, f ⟨i.val,by omega⟩) +
      ∑ j : Fin b, f ⟨a+j.val,by omega⟩ := by
  subst n
  rw [Fin.sum_univ_add]
  rfl


theorem capGen_diff_basis (X : TopCat) (a r : ℕ)
    (β : (singularChainsOf X).X r →ₗ[ℚ] ℚ) (s : Simplex X (a+r+1)) :
    capGen X (a+r) a r le_rfl β
      ((singularChainsOf X).d (a+r+1) (a+r) (simplexChain X (a+r+1) s)) -
    (singularChainsOf X).d (a+1) a
      (capGen X (a+r+1) (a+1) r (by omega) β (simplexChain X (a+r+1) s)) =
    (-1:ℚ)^a • capGen X (a+r+1) a (r+1) (by omega)
      (β.comp ((singularChainsOf X).d (r+1) r).hom) (simplexChain X (a+r+1) s) := by
  rw [actual_boundary_basis X (a+r) s, map_sum]
  simp only [map_smul, capGen_basis, LinearMap.comp_apply]
  rw [actual_boundary_basis X a, actual_boundary_basis X r]
  simp only [map_sum, map_smul]
  let U : Fin (a+r+2) → (singularChainsOf X).X a := fun i =>
    (-1:ℚ)^i.val • β (simplexChain X r
      (segment X (a+r) r a le_rfl (actualFace X (a+r) i s))) •
      simplexChain X a (segment X (a+r) a 0 (by omega) (actualFace X (a+r) i s))
  let c := β (simplexChain X r (segment X (a+r+1) r (a+1) (by omega) s))
  let F : Fin (a+2) → (singularChainsOf X).X a := fun i =>
    simplexChain X a (actualFace X a i (segment X (a+r+1) (a+1) 0 (by omega) s))
  let t : Fin (r+2) → ℚ := fun j =>
    β (simplexChain X r (actualFace X r j (segment X (a+r+1) (r+1) a (by omega) s)))
  let v := simplexChain X a (segment X (a+r+1) a 0 (by omega) s)
  change (∑ i, U i) - c • (∑ i, (-1:ℚ)^i.val • F i) =
    (-1:ℚ)^a • ((∑ j, (-1:ℚ)^j.val • t j) • v)
  have hleft : (∑ i : Fin (a+1), U ⟨i.val,by omega⟩) =
      c • (∑ i : Fin (a+1), (-1:ℚ)^i.val • F i.castSucc) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [U, c, F]
    rw [segment_face_before X (a+r) r a le_rfl _ (by dsimp; omega) s]
    rw [segment_face_inside X (a+r) a 0 (by omega) _ i.castSucc (by simp) s]
    rw [smul_comm]
  have htail : (∑ j : Fin (r+1), U ⟨a+1+j.val,by omega⟩) =
      (-1:ℚ)^a • ((∑ j : Fin (r+1), (-1:ℚ)^j.succ.val • t j.succ) • v) := by
    rw [Finset.sum_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [U,t,v]
    rw [segment_face_after X (a+r) a 0 (by omega) _ (by dsimp; omega) s]
    rw [segment_face_inside X (a+r) r a le_rfl _ j.succ (by simp [Nat.add_comm,Nat.add_left_comm]) s]
    simp only [smul_smul]
    congr 1
    have hp : (-1:ℚ)^(a+1+j.val) = (-1:ℚ)^a * (-1:ℚ)^(j.val+1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hp,mul_assoc]
  have hlast : F (Fin.last (a+1)) = v := by
    dsimp [F,v]
    rw [segment_last]
  have hzero : t (0 : Fin (r+2)) = c := by
    dsimp [t,c]
    rw [segment_zero]
  rw [partition_sum (a+r+2) (a+1) (r+1) (by omega) U, hleft, htail,
    Fin.sum_univ_castSucc (fun i : Fin (a+2) => (-1:ℚ)^i.val • F i),
    Fin.sum_univ_succ (fun j : Fin (r+2) => (-1:ℚ)^j.val • t j),
    hlast, hzero]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, pow_zero, one_smul,
    smul_add, add_smul, pow_succ, smul_smul, mul_neg, mul_one, neg_smul]
  rw [smul_neg,smul_smul,mul_comm c ((-1:ℚ)^a)]
  abel


theorem capGen_diff (X : TopCat) (a r : ℕ)
    (β : (singularChainsOf X).X r →ₗ[ℚ] ℚ) (z : (singularChainsOf X).X (a+r+1)) :
    capGen X (a+r) a r le_rfl β
      ((singularChainsOf X).d (a+r+1) (a+r) z) -
    (singularChainsOf X).d (a+1) a
      (capGen X (a+r+1) (a+1) r (by omega) β z) =
    (-1:ℚ)^a • capGen X (a+r+1) a (r+1) (by omega)
      (β.comp ((singularChainsOf X).d (r+1) r).hom) z := by
  obtain ⟨b,hb⟩ := chain_expansion X (a+r+1) z
  rw [hb]
  simp only [map_sum,map_smul]
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← smul_sub,capGen_diff_basis,smul_comm]

def chainDegreeCast (X : TopCat) {n m : ℕ} (h : n=m)
    (z : (singularChainsOf X).X n) : (singularChainsOf X).X m := h ▸ z

theorem capGen_eq_capPort_cast (X : TopCat) (n k r : ℕ) (h : n=k+r)
    (β : (singularChainsOf X).X r →ₗ[ℚ] ℚ) (z : (singularChainsOf X).X n) :
    capGen X n k r (by omega) β z = capPort X k r β (chainDegreeCast X h z) := by
  subst n
  rw [capGen_eq_capPort]
  rfl

theorem capPort_differential (X : TopCat) (a r : ℕ)
    (β : (singularChainsOf X).X r →ₗ[ℚ] ℚ) (z : (singularChainsOf X).X (a+r+1)) :
    capPort X a r β ((singularChainsOf X).d (a+r+1) (a+r) z) -
      (singularChainsOf X).d (a+1) a
        (capPort X (a+1) r β (chainDegreeCast X (by omega) z)) =
    (-1:ℚ)^a • capPort X a (r+1) (β.comp ((singularChainsOf X).d (r+1) r).hom) z := by
  have h := capGen_diff X a r β z
  rw [capGen_eq_capPort, capGen_eq_capPort_cast X (a+r+1) (a+1) r (by omega),
    capGen_eq_capPort_cast X (a+r+1) a (r+1) (by omega)] at h
  exact h

#print axioms capPort_differential
end GSTNativeActualCapDifferential
