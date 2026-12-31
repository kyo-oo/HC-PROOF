import GSTNativeDualCapFlagGrouping
import GSTNativeDualFlagBlockSets
import Mathlib.Logic.Equiv.Set

/-! Actual exhaustive finite middle-flag indexing, with the subset bank
rather than a formal enumeration assumption. -/
noncomputable section
namespace GSTNativeMiddleFlagEnumeration
open Equiv GSTNativeDualFlagBlockSets

def prefixRange (a b:ℕ) (σ:Perm (Fin (a+b))) : Set (Fin (a+b)) :=
  Set.range (fun i:Fin a => σ (Fin.castAdd b i))

def suffixRange (a b:ℕ) (σ:Perm (Fin (a+b))) : Set (Fin (a+b)) :=
  Set.range (fun i:Fin b => σ (Fin.natAdd a i))

theorem suffix_eq_compl (a b:ℕ) (σ:Perm (Fin (a+b))) :
    suffixRange a b σ = (prefixRange a b σ)ᶜ := by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    intro hx
    obtain ⟨i,hi⟩ := hx
    have h := congrArg Fin.val (σ.injective hi)
    simp only [Fin.val_castAdd,Fin.val_natAdd] at h
    omega
  · intro hx
    obtain ⟨y,rfl⟩ := σ.surjective x
    refine Fin.addCases (m:=a) (n:=b) ?_ ?_ y hx
    · intro i h
      exact (h ⟨i,rfl⟩).elim
    · intro j _
      exact ⟨j,rfl⟩

theorem same_range_match {A B:Type*} (f g:A→B)
    (hf:Function.Injective f) (hg:Function.Injective g)
    (h:Set.range f=Set.range g) :
    ∃ p:Perm A, ∀ i,f (p i)=g i := by
  let p := (Equiv.ofInjective g hg).trans
      ((Equiv.setCongr h.symm).trans (Equiv.ofInjective f hf).symm)
  refine ⟨p,?_⟩
  intro i
  change f ((Equiv.ofInjective f hf).symm
      ((Equiv.setCongr h.symm) ((Equiv.ofInjective g hg) i))) = g i
  exact Equiv.apply_ofInjective_symm hf ((Equiv.setCongr h.symm) ((Equiv.ofInjective g hg) i))

theorem same_prefix_split (a b:ℕ) (σ τ:Perm (Fin (a+b)))
    (h:prefixRange a b σ=prefixRange a b τ) :
    ∃ p:Perm (Fin a), ∃ q:Perm (Fin b),
    τ=σ*blockPermutation a b p q := by
  obtain ⟨p,hp⟩:=same_range_match
    (fun i:Fin a=>σ (Fin.castAdd b i))
    (fun i:Fin a=>τ (Fin.castAdd b i))
    (σ.injective.comp (Fin.castAdd_injective _ _))
    (τ.injective.comp (Fin.castAdd_injective _ _)) h
  have hs:suffixRange a b σ=suffixRange a b τ := by
    rw [suffix_eq_compl,suffix_eq_compl,h]
  obtain ⟨q,hq⟩:=same_range_match
    (fun i:Fin b=>σ (Fin.natAdd a i))
    (fun i:Fin b=>τ (Fin.natAdd a i))
    (σ.injective.comp (Fin.natAdd_injective _ _))
    (τ.injective.comp (Fin.natAdd_injective _ _)) hs
  refine ⟨p,q,?_⟩
  apply Equiv.ext
  intro x
  refine Fin.addCases (m:=a) (n:=b) ?_ ?_ x
  · intro i
    rw [block_apply_left]
    exact (hp i).symm
  · intro j
    rw [block_apply_right]
    exact (hq j).symm

def MiddleBank (a b:ℕ) := Set.range (prefixRange a b)

noncomputable instance (a b:ℕ) : Fintype (MiddleBank a b) := by
  unfold MiddleBank
  exact Fintype.ofFinite _

def middleRep (a b:ℕ) (d:MiddleBank a b) : Perm (Fin (a+b)) :=
  Classical.choose d.property

theorem middleRep_prefix (a b:ℕ) (d:MiddleBank a b) :
    prefixRange a b (middleRep a b d)=d.val :=
  Classical.choose_spec d.property

def enumerate (a b:ℕ)
    (z:MiddleBank a b × (Perm (Fin a) × Perm (Fin b))) :
    Perm (Fin (a+b)) :=
  middleRep a b z.1 * blockPermutation a b z.2.1 z.2.2

theorem enumerate_prefix (a b:ℕ)
    (z:MiddleBank a b × (Perm (Fin a) × Perm (Fin b))) :
    prefixRange a b (enumerate a b z)=z.1.val := by
  unfold prefixRange enumerate
  rw [block_full_prefix]
  exact middleRep_prefix a b z.1

theorem enumerate_bijective (a b:ℕ) :
    Function.Bijective (enumerate a b) := by
  constructor
  · rintro ⟨d,p,q⟩ ⟨d',p',q'⟩ h
    have hd : d=d' := Subtype.ext
      ((enumerate_prefix a b (d,p,q)).symm.trans
        ((congrArg (prefixRange a b) h).trans (enumerate_prefix a b (d',p',q'))))
    subst d'
    have hp:p=p' := by
      apply Equiv.ext
      intro i
      apply (Fin.castAdd_injective a b)
      apply (middleRep a b d).injective
      have hh := congrArg (fun σ:Perm (Fin (a+b))=>σ (Fin.castAdd b i)) h
      change (middleRep a b d * blockPermutation a b p q) (Fin.castAdd b i) =
        (middleRep a b d * blockPermutation a b p' q') (Fin.castAdd b i) at hh
      rw [block_apply_left,block_apply_left] at hh
      exact hh
    have hq:q=q' := by
      apply Equiv.ext
      intro j
      apply (Fin.natAdd_injective b a)
      apply (middleRep a b d).injective
      have hh := congrArg (fun σ:Perm (Fin (a+b))=>σ (Fin.natAdd a j)) h
      change (middleRep a b d * blockPermutation a b p q) (Fin.natAdd a j) =
        (middleRep a b d * blockPermutation a b p' q') (Fin.natAdd a j) at hh
      rw [block_apply_right,block_apply_right] at hh
      exact hh
    subst p'
    subst q'
    rfl
  · intro τ
    let d:MiddleBank a b := ⟨prefixRange a b τ,⟨τ,rfl⟩⟩
    have hh:prefixRange a b (middleRep a b d)=prefixRange a b τ :=
      middleRep_prefix a b d
    obtain ⟨p,q,h⟩:=same_prefix_split a b (middleRep a b d) τ hh
    exact ⟨(d,p,q),h.symm⟩

def middleFlagEquiv (a b:ℕ) :
    MiddleBank a b × (Perm (Fin a) × Perm (Fin b)) ≃ Perm (Fin (a+b)) :=
  Equiv.ofBijective (enumerate a b) (enumerate_bijective a b)

theorem middleFlagEquiv_apply (a b:ℕ)
    (z:MiddleBank a b × (Perm (Fin a) × Perm (Fin b))) :
    middleFlagEquiv a b z=middleRep a b z.1*blockPermutation a b z.2.1 z.2.2 := rfl


/-- Realized prefix bank is exactly the finite subsets having cardinal a. -/
theorem middleBank_iff_card (a b:ℕ) (S:Set (Fin (a+b))) :
    S ∈ MiddleBank a b ↔ Nat.card S=a := by
  classical
  constructor
  · rintro ⟨σ,rfl⟩
    let e := Equiv.ofInjective (fun i:Fin a=>σ (Fin.castAdd b i))
      (σ.injective.comp (Fin.castAdd_injective _ _))
    change Nat.card (Set.range (fun i:Fin a=>σ (Fin.castAdd b i)))=a
    rw [← Nat.card_congr e, Nat.card_fin]
  · intro h
    have hcompl : Nat.card (Sᶜ : Set (Fin (a+b)))=b := by
      have hh := Nat.card_congr (Equiv.Set.sumCompl S)
      rw [Nat.card_sum,Nat.card_fin,h] at hh
      omega
    letI : Fintype S := Fintype.ofFinite _
    letI : Fintype (Sᶜ : Set (Fin (a+b))) := Fintype.ofFinite _
    let e : Fin a ≃ S := (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card,h])).symm
    let f : Fin b ≃ (Sᶜ : Set (Fin (a+b))) :=
      (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card,hcompl])).symm
    let σ : Perm (Fin (a+b)) :=
      (finSumFinEquiv.symm.trans (Equiv.sumCongr e f)).trans (Equiv.Set.sumCompl S)
    have hleft (i:Fin a) : σ (Fin.castAdd b i) = (e i).val := by
      simp [σ]
    refine ⟨σ,?_⟩
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      change σ (Fin.castAdd b i) ∈ S
      rw [hleft]
      exact (e i).property
    · intro hx
      obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      exact ⟨i,(hleft i).trans (congrArg Subtype.val hi)⟩

/-- Specialization of exact cap grouping to the actual exhaustive middle
subset enumeration. Neither enumeration nor its sign factorization is a
hypothesis. The two literal port identities still require their geometric
barycentric affine simplex comparison. -/
theorem cap_actual_middle_fibers (X:TopCat) (k r:ℕ)
    (β:(GSTNativeSingularDetectorChain.singularChainsOf X).X r→ₗ[ℚ]ℚ)
    (s:Perm (Fin (k+1+r))→GSTNativeFiniteChainCalibration.Simplex X (k+r))
    (f:MiddleBank (k+1) r→Perm (Fin (k+1))→GSTNativeFiniteChainCalibration.Simplex X k)
    (b:MiddleBank (k+1) r→Perm (Fin r)→GSTNativeFiniteChainCalibration.Simplex X r)
    (hf:∀ d p q,GSTNativeActualCapPort.front X k r
        (s (middleRep (k+1) r d * blockPermutation (k+1) r p q))=f d p)
    (hb:∀ d p q,GSTNativeActualCapPort.back X k r
        (s (middleRep (k+1) r d * blockPermutation (k+1) r p q))=b d q) :
    GSTNativeActualCapPort.capPort X k r β
      (∑ u,GSTNativeDualCapFlagGrouping.signQ u • GSTNativeFiniteChainCalibration.simplexChain X (k+r) (s u)) =
      ∑ d,GSTNativeDualCapFlagGrouping.signQ (middleRep (k+1) r d) •
        (β (∑ q,GSTNativeDualCapFlagGrouping.signQ q • GSTNativeFiniteChainCalibration.simplexChain X r (b d q)) •
          ∑ p,GSTNativeDualCapFlagGrouping.signQ p • GSTNativeFiniteChainCalibration.simplexChain X k (f d p)) := by
  classical
  exact GSTNativeDualCapFlagGrouping.cap_all_flag_fibers X k r β
    (middleRep (k+1) r) (middleFlagEquiv (k+1) r) (middleFlagEquiv_apply (k+1) r)
    s f b hf hb

#print axioms middleBank_iff_card
#print axioms cap_actual_middle_fibers
#print axioms same_prefix_split
#print axioms enumerate_bijective
#print axioms middleFlagEquiv_apply
end GSTNativeMiddleFlagEnumeration
