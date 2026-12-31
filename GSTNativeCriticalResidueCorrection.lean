import GSTNativeRelativeDetectorDecomposition

/-! Exact correction of a genuine supported cocycle
onto a smaller closed carrier, through actual complement-chain ranges.
No universal source existence is asserted. -/
noncomputable section
namespace GSTNativeCriticalResidueCorrection
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeRelativeDetectorDecomposition

abbrev Ch (X:TopCat) (n:ℕ) := (singularChainsOf X).X n

theorem compress_support (X : TopCat) (T W : Set X) (n : ℕ)
    (ψ : cocycles X n)
    (h : ∀ c : Ch X n,
      c ∈ LinearMap.range (complementChain X T n).hom →
      (singularChainsOf X).d n ((ComplexShape.up ℕ).prev n) c ∈ LinearMap.range (complementChain X W ((ComplexShape.up ℕ).prev n)).hom →
      cochainRead X n ψ c = 0) :
    ∃ χ : Ch X ((ComplexShape.up ℕ).prev n) →ₗ[ℚ] ℚ, ∃ φ : cocycles X n,
      (∀ a, χ (complementChain X W ((ComplexShape.up ℕ).prev n) a) = 0) ∧
      (∀ a, cochainRead X n φ (complementChain X T n a) = 0) ∧
      (∀ c, cochainRead X n φ c = cochainRead X n ψ c - χ ((singularChainsOf X).d n ((ComplexShape.up ℕ).prev n) c)) ∧
      classOfCocycle X n φ = classOfCocycle X n ψ := by
  let A := LinearMap.range (complementChain X W ((ComplexShape.up ℕ).prev n)).hom
  let B := LinearMap.range (complementChain X T n).hom
  let d := ((singularChainsOf X).d n ((ComplexShape.up ℕ).prev n)).hom
  let f : B →ₗ[ℚ] (Ch X ((ComplexShape.up ℕ).prev n) ⧸ A) := A.mkQ.comp (d.comp B.subtype)
  let r : B →ₗ[ℚ] ℚ := (cochainRead X n ψ).comp B.subtype
  have hk : ∀ c ∈ LinearMap.ker f, r c = 0 := by
    intro c hc
    have he := LinearMap.mem_ker.mp hc
    change A.mkQ (d c) = 0 at he
    exact h c c.property ((Submodule.Quotient.mk_eq_zero A).mp he)
  obtain ⟨η,hη⟩ := GSTNativeDetectorCyclePairing.factor_through_boundary f r hk
  let χ : Ch X ((ComplexShape.up ℕ).prev n) →ₗ[ℚ] ℚ := η.comp A.mkQ
  let χ' := wrapCochain X ((ComplexShape.up ℕ).prev n) χ
  let δ : cocycles X n := (dualShortComplex X n).moduleCatToCycles χ'
  have hd : ∀ c : Ch X n, cochainRead X n δ c = χ (d c) := by
    intro c
    change ModuleCat.Hom.hom ((singularCochainsOf X).d ((ComplexShape.up ℕ).prev n) n χ') c = χ (d c)
    exact dual_eval X ((ComplexShape.up ℕ).prev n) n χ' c
  have hδ : classOfCocycle X n δ = 0 :=
    (class_zero_iff_boundary X n δ).mpr ⟨χ',rfl⟩
  refine ⟨χ,ψ-δ,?_,?_,?_,?_⟩
  · intro a
    change η (A.mkQ ((complementChain X W ((ComplexShape.up ℕ).prev n)).hom a)) = 0
    rw [show A.mkQ ((complementChain X W ((ComplexShape.up ℕ).prev n)).hom a) = 0 from (Submodule.Quotient.mk_eq_zero A).mpr ⟨a,rfl⟩, map_zero]
  · intro a
    let c : B := ⟨(complementChain X T n).hom a,⟨a,rfl⟩⟩
    have he := LinearMap.congr_fun hη c
    change χ (d c) = cochainRead X n ψ c at he
    rw [map_sub,LinearMap.sub_apply,hd]
    exact sub_eq_zero.mpr he.symm
  · intro c
    rw [map_sub,LinearMap.sub_apply,hd]
  · rw [map_sub,hδ,sub_zero]

theorem compression_necessity (X : TopCat) (T W : Set X) (n : ℕ)
    (ψ φ : cocycles X n) (χ : Ch X ((ComplexShape.up ℕ).prev n) →ₗ[ℚ] ℚ)
    (hχ : ∀ a,χ (complementChain X W ((ComplexShape.up ℕ).prev n) a)=0)
    (hφ : ∀ a,cochainRead X n φ (complementChain X T n a)=0)
    (hcorr : ∀ c,cochainRead X n φ c=cochainRead X n ψ c-χ ((singularChainsOf X).d n ((ComplexShape.up ℕ).prev n) c)) :
    ∀ c : Ch X n,
      c ∈ LinearMap.range (complementChain X T n).hom →
      (singularChainsOf X).d n ((ComplexShape.up ℕ).prev n) c ∈ LinearMap.range (complementChain X W ((ComplexShape.up ℕ).prev n)).hom →
      cochainRead X n ψ c=0 := by
  intro c hc hd
  obtain ⟨a,ha⟩ := hc
  obtain ⟨b,hb⟩ := hd
  have he := hcorr c
  have hh : cochainRead X n φ c=0 := by rw [←ha]; exact hφ a
  have hz : χ ((singularChainsOf X).d n ((ComplexShape.up ℕ).prev n) c)=0 := by rw [←hb]; exact hχ b
  rw [hh,hz,sub_zero] at he
  exact he.symm

#print axioms compress_support
#print axioms compression_necessity
end GSTNativeCriticalResidueCorrection

