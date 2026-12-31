import GSTNativeSmoothLocalUnitPulse
import GSTNativeNormalDerivationRegularity
import GSTNativeChosenTangentLift

/-! Exact normal and residue tangential coordinate rows in an actual
smooth local ring. This pays all mixed row corrections without
assuming formal orthogonality. -/
noncomputable section
namespace GSTNativeCombinedTangentRows
open IsLocalRing GSTNativeSmoothLocalUnitPulse GSTNativeSmoothDifferentialBasis GSTNativeSplitConormalDerivation GSTNativeNormalDerivationRegularity
open scoped BigOperators
universe u
variable {K R : Type u} [Field K] [CharZero K] [CommRing R] [Algebra K R] [IsLocalRing R] [Algebra.EssFiniteType K R] [Algebra.FormallySmooth K R]

theorem exact_combined_rows {n r : ℕ}
    (x : Fin n → R) (δ : Fin n → Derivation K R R)
    (hx : Ideal.span (Set.range x) = maximalIdeal R)
    (hδ : ∀ i j, residue R (δ i (x j)) = if i=j then 1 else 0)
    (v : Fin r → ResidueField R) (E : Fin r → Derivation K (ResidueField R) (ResidueField R))
    (hE : ∀ i j, E i (v j) = if i=j then 1 else 0) :
    ∃ (y : Fin r → R) (d : Fin n → Derivation K R R) (e : Fin r → Derivation K R R),
      (∀ j, residue R (y j)=v j) ∧
      (∀ i k, d i (x k)=if i=k then 1 else 0) ∧
      (∀ i j, d i (y j)=0) ∧
      (∀ j i, e j (x i)=0) ∧
      (∀ j k, e j (y k)=if j=k then 1 else 0) := by
  classical
  choose y hy using fun j => residue_surjective (R := R) (v j)
  let N : Fin n → Derivation K R (ResidueField R) := fun i =>
    (Algebra.linearMap R (ResidueField R)).compDer (δ i)
  let T : Fin r → Derivation K R (ResidueField R) := fun j => (E j).compAlgebraMap R
  have hNx (i k : Fin n) : N i (x k) = if i=k then 1 else 0 := by
    change residue R (δ i (x k)) = _
    exact hδ i k
  have hTx (j : Fin r) (i : Fin n) : T j (x i)=0 := by
    change E j (residue R (x i))=0
    have hz : residue R (x i)=0 := by
      apply (residue_eq_zero_iff _).mpr
      rw [←hx]
      exact Ideal.subset_span ⟨i,rfl⟩
    rw [hz,map_zero]
  have hTy (j k : Fin r) : T j (y k)=if j=k then 1 else 0 := by
    change E j (residue R (y k)) = _
    rw [hy,hE]
  let C : Fin n → Derivation K R (ResidueField R) := fun i =>
    N i - ∑ j, N i (y j) • T j
  have hsum (i : Fin n) (z : R) :
      (∑ j, N i (y j) • T j) z = ∑ j, N i (y j)*T j z := by
    let ev : Derivation K R (ResidueField R) →+ ResidueField R :=
      {toFun := fun f=>f z, map_zero' := rfl, map_add' _ _ := rfl}
    change ev (∑ j, N i (y j) • T j) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rfl
  have hCx (i k : Fin n) : C i (x k)=if i=k then 1 else 0 := by
    change (N i - ∑ j, N i (y j) • T j) (x k)=_
    rw [Derivation.sub_apply,hsum,hNx]
    simp [hTx]
  have hCy (i : Fin n) (k : Fin r) : C i (y k)=0 := by
    change (N i - ∑ j, N i (y j) • T j) (y k)=_
    rw [Derivation.sub_apply,hsum,Finset.sum_eq_single k]
    · simp [hTy]
    · intro j _ hj
      simp [hTy,hj]
    · simp
  let Z : Fin n ⊕ Fin r → R := Sum.elim x y
  let W : Fin n ⊕ Fin r → Derivation K R (ResidueField R) := Sum.elim C T
  have hW : ∀ i k, W i (Z k)=if i=k then 1 else 0 := by
    intro i k
    cases i <;> cases k <;> simp [Z,W,hCx,hCy,hTx,hTy]
  obtain ⟨m,a,b,hb⟩ := smooth_local_differential_basis (K:=K) (R:=R)
  obtain ⟨L,hL⟩ := lift_reduced_normal_derivations b Z W hW
  let ε : Fin n ⊕ Fin r ≃ Fin (n+r) := finSumFinEquiv
  have hL' (i j : Fin (n+r)) : residue R (L (ε.symm i) (Z (ε.symm j))) = if i=j then 1 else 0 := by
    rw [hL]
    by_cases h : i=j
    · simp [h]
    · simp [h, ε.symm.injective.ne h]
  obtain ⟨U,hU⟩ := exact_normal_derivations (fun i=>Z (ε.symm i)) (fun i=>L (ε.symm i)) hL'
  refine ⟨y,fun i=>U (ε (Sum.inl i)),fun j=>U (ε (Sum.inr j)),hy,?_,?_,?_,?_⟩
  · intro i k
    simpa [Z] using hU (ε (Sum.inl i)) (ε (Sum.inl k))
  · intro i j
    simpa [Z] using hU (ε (Sum.inl i)) (ε (Sum.inr j))
  · intro j i
    simpa [Z] using hU (ε (Sum.inr j)) (ε (Sum.inl i))
  · intro j k
    simpa [Z] using hU (ε (Sum.inr j)) (ε (Sum.inr k))

/-- Local smooth normal coordinates extend to exact tangent coordinates
of any cardinality within the genuine residue transcendence degree. -/
theorem native_actual_combined_rows [IsNoetherianRing R] (r:ℕ)
    (hr : (r : Cardinal.{u}) ≤ Algebra.trdeg K (ResidueField R)) :
    ∃ (x : Fin (Module.finrank (ResidueField R) (CotangentSpace R))→R)
      (y : Fin r → R)
      (d : Fin (Module.finrank (ResidueField R) (CotangentSpace R))→Derivation K R R)
      (e : Fin r→Derivation K R R),
      Ideal.span (Set.range x)=maximalIdeal R ∧
      (∀ i k,d i (x k)=if i=k then 1 else 0) ∧
      (∀ i j,d i (y j)=0) ∧
      (∀ j i,e j (x i)=0) ∧
      (∀ j k,e j (y k)=if j=k then 1 else 0) := by
  classical
  letI : Algebra.EssFiniteType K (ResidueField R) := Algebra.EssFiniteType.of_surjective (Ideal.Quotient.mkₐ K (maximalIdeal R)) Ideal.Quotient.mk_surjective
  obtain ⟨ι,t,ht⟩:=exists_isTranscendenceBasis' K (ResidueField R)
  obtain ⟨inj⟩ : Nonempty (Fin r ↪ ι) := Cardinal.lift_mk_le'.mp (by simpa only [Cardinal.lift_mk_fin,Cardinal.lift_uzero,ht.cardinalMk_eq_trdeg] using hr)
  have hd : ∀ j:Fin r,∃ E:Derivation K (ResidueField R) (ResidueField R), ∀ i,E (t i)=if i=inj j then 1 else 0 :=
    fun j=>GSTNativeChosenTangentLift.native_chosen_tangent_derivation t ht (fun i=>if i=inj j then 1 else 0)
  choose E hE using hd
  have hread : ∀ j k,E j (t (inj k))=if j=k then 1 else 0 := by
    intro j k
    rw [hE j]
    by_cases h:j=k
    · simp [h]
    · simp [h,inj.injective.ne (Ne.symm h)]
  obtain ⟨x,δ,hx,hδ⟩:=native_normal_parameters_derivations (K:=K) (R:=R)
  obtain ⟨y,d,e,_,hd,hy,he,ht⟩:=exact_combined_rows x δ hx hδ (t ∘ inj) E hread
  exact ⟨x,y,d,e,hx,hd,hy,he,ht⟩
#print axioms exact_combined_rows
#print axioms native_actual_combined_rows
end GSTNativeCombinedTangentRows
