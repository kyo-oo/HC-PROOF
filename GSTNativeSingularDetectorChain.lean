import GSTNativeDetectorCyclePairing
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Original analytic singular-chain detector

For finite-dimensional rational singular cohomology in every degree,
every prescribed rational functional is evaluation on an actual
rational singular cycle.  The construction uses the owner's already
defined singular chain/cocycle presentation and exact dual differential.
It supplies a global topological detector for placement experiments,
not an algebraic source or the identifying theorem for its intersection
with an algebraic subvariety.
-/
noncomputable section
namespace GSTNativeSingularDetectorChain
open CategoryTheory AlgebraicTopology
open GSTNativeDetectorCyclePairing

/-- Exactly the owner's genuine raw-space chain definition in
GSTSingularCohomologyMaps.singularChainsOf and Stage2F. -/
def singularChainsOf (X : TopCat) : ChainComplex (ModuleCat ℚ) ℕ :=
  ((singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)).obj X

def singularCochainsOf (X : TopCat) : CochainComplex (ModuleCat ℚ) ℕ :=
  (singularChainsOf X).linearYonedaObj ℚ (ModuleCat.of ℚ ℚ)

def singularCohomologyObjOf (X : TopCat) (n : ℕ) : ModuleCat ℚ :=
  (singularCochainsOf X).homology n

abbrev singularCohomologyOf (X : TopCat) (n : ℕ) : Type :=
  singularCohomologyObjOf X n

instance (X : TopCat) (n : ℕ) : AddCommGroup (singularCohomologyOf X n) :=
  inferInstance

instance (X : TopCat) (n : ℕ) : Module ℚ (singularCohomologyOf X n) :=
  inferInstance

/-- The following quotient and dual evaluation are exactly the owner's
local machinery in GSTNonzeroCohomologyOfHomology (same definitions
and the proved differential comparison). Extracted here so the
detector theorem does not import the old giant Hodge dependency cone. -/
abbrev dualShortComplex (X : TopCat) (n : ℕ) : ShortComplex (ModuleCat ℚ) :=
  (singularCochainsOf X).sc n

abbrev dualHomologyIso (X : TopCat) (n : ℕ) :=
  (dualShortComplex X n).moduleCatHomologyIso

/-- The owner short complex already uses the exact shape predecessor.
This definitional version also includes degree zero. -/
theorem dualSc_f (X : TopCat) (n : ℕ) :
    (dualShortComplex X n).f =
      (singularCochainsOf X).d ((ComplexShape.up ℕ).prev n) n := by
  rfl

theorem cochains_d (X : TopCat) (i j : ℕ) :
    (singularCochainsOf X).d i j =
      ModuleCat.ofHom (Linear.leftComp ℚ (ModuleCat.of ℚ ℚ)
        ((singularChainsOf X).d j i)) := by
  unfold singularCochainsOf
  exact ChainComplex.linearYonedaObj_d (singularChainsOf X) ℚ (ModuleCat.of ℚ ℚ) i j

theorem dual_eval (X : TopCat) (i j : ℕ) (ψ : (singularCochainsOf X).X i)
    (w : (singularChainsOf X).X j) :
    ModuleCat.Hom.hom ((singularCochainsOf X).d i j ψ) w =
      ψ.hom ((singularChainsOf X).d j i w) := by
  rw [cochains_d]
  simp only [ModuleCat.ofHom_apply, Linear.leftComp_apply]
  rfl

def wrapCochain (X : TopCat) (n : ℕ)
    (φ : ↥((singularChainsOf X).X n) →ₗ[ℚ] ℚ) :
    (singularCochainsOf X).X n := ModuleCat.ofHom φ

theorem wrapCochain_hom (X : TopCat) (n : ℕ)
    (φ : ↥((singularChainsOf X).X n) →ₗ[ℚ] ℚ) :
    ModuleCat.Hom.hom (wrapCochain X n φ) = φ := rfl

local instance (priority := high + 1) instChainModule (X : TopCat) (n : ℕ) :
    Module ℚ ↥((singularChainsOf X).X n) :=
  ((singularChainsOf X).X n).isModule

local instance (priority := high + 1) instDualModule (X : TopCat) (n : ℕ) :
    Module ℚ ↥((dualShortComplex X n).X₂) :=
  ((dualShortComplex X n).X₂).isModule

abbrev cycles (X : TopCat) (n : ℕ) :=
  LinearMap.ker (ModuleCat.Hom.hom
    ((singularChainsOf X).d n ((ComplexShape.up ℕ).prev n)))

abbrev cocycles (X : TopCat) (n : ℕ) :=
  LinearMap.ker (ModuleCat.Hom.hom (dualShortComplex X n).g)

/-- Actual quotient class of a cocycle, using the owner's explicit
singular cohomology presentation. -/
def classOfCocycle (X : TopCat) (n : ℕ) :
    cocycles X n →ₗ[ℚ] singularCohomologyOf X n :=
  (dualHomologyIso X n).inv.hom.comp
    (LinearMap.range (dualShortComplex X n).moduleCatToCycles).mkQ

/-- An actual degree-n cocycle as a linear functional on actual degree-n
chains. The equivalence is the module category's hom/linear-map functor. -/
def cochainRead (X : TopCat) (n : ℕ) :
    cocycles X n →ₗ[ℚ] (↥((singularChainsOf X).X n) →ₗ[ℚ] ℚ) :=
  ModuleCat.homLinearEquiv.toLinearMap.comp (cocycles X n).subtype

@[simp]
theorem cochainRead_apply (X : TopCat) (n : ℕ)
    (φ : cocycles X n) (z : (singularChainsOf X).X n) :
    cochainRead X n φ z = φ.val.hom z := rfl

theorem classOfCocycle_surj (X : TopCat) (n : ℕ) :
    Function.Surjective (classOfCocycle X n) := by
  intro h
  obtain ⟨Q, hQ⟩ := (dualHomologyIso X n).toLinearEquiv.symm.surjective h
  obtain ⟨φ,rfl⟩ := (LinearMap.range (dualShortComplex X n).moduleCatToCycles).mkQ_surjective Q
  exact ⟨φ,hQ⟩

theorem class_zero_iff_boundary (X : TopCat) (n : ℕ) (φ : cocycles X n) :
    classOfCocycle X n φ = 0 ↔
      φ ∈ LinearMap.range (dualShortComplex X n).moduleCatToCycles := by
  have hinj : Function.Injective (dualHomologyIso X n).inv.hom :=
    (dualHomologyIso X n).toLinearEquiv.symm.injective
  change (dualHomologyIso X n).inv.hom
      ((LinearMap.range (dualShortComplex X n).moduleCatToCycles).mkQ φ) = 0 ↔ _
  constructor
  · intro h
    have hh := hinj (h.trans (map_zero (dualHomologyIso X n).inv.hom).symm)
    exact (Submodule.Quotient.mk_eq_zero _).mp hh
  · intro h
    have hzero : (LinearMap.range (dualShortComplex X n).moduleCatToCycles).mkQ φ = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr h
    exact (congrArg (dualHomologyIso X n).inv.hom hzero).trans (map_zero _)

/-- Every coboundary evaluates to zero on actual singular cycles. -/
theorem boundary_blind (X : TopCat) (n : ℕ)
    (φ : cocycles X n) (hφ : φ ∈ LinearMap.ker (classOfCocycle X n))
    (z : cycles X n) : cochainRead X n φ z = 0 := by
  obtain ⟨ψ,hψ⟩ := (class_zero_iff_boundary X n φ).mp hφ
  have he : ModuleCat.Hom.hom (dualShortComplex X n).f ψ = φ.val :=
    congrArg Subtype.val hψ
  let ψ0 : (singularCochainsOf X).X ((ComplexShape.up ℕ).prev n) := ψ
  have he' : (singularCochainsOf X).d ((ComplexShape.up ℕ).prev n) n ψ0 = φ.val := he
  rw [cochainRead_apply, ← he']
  have hz : (singularChainsOf X).d n ((ComplexShape.up ℕ).prev n) z.val = 0 :=
    z.property
  exact (dual_eval X ((ComplexShape.up ℕ).prev n) n ψ0 z.val).trans (by rw [hz]; exact map_zero _)

/-- Conversely a cocycle silent on every actual singular cycle is a
coboundary, by native chain boundary factorization then the owner's
verified dual differential formula. -/
theorem closed_blind_is_boundary (X : TopCat) (n : ℕ)
    (φ : cocycles X n) (hφ : ∀ z : cycles X n, cochainRead X n φ z = 0) :
    classOfCocycle X n φ = 0 := by
  let d := ModuleCat.Hom.hom
    ((singularChainsOf X).d n ((ComplexShape.up ℕ).prev n))
  obtain ⟨ψ,hψ⟩ := factor_through_boundary d (cochainRead X n φ)
    (fun z hz => hφ ⟨z,hz⟩)
  let ψ' := wrapCochain X ((ComplexShape.up ℕ).prev n) ψ
  have he : ModuleCat.Hom.hom (dualShortComplex X n).f ψ' = φ.val := by
    change (singularCochainsOf X).d ((ComplexShape.up ℕ).prev n) n ψ' = φ.val
    apply ModuleCat.hom_injective
    ext z
    calc ModuleCat.Hom.hom ((singularCochainsOf X).d ((ComplexShape.up ℕ).prev n) n ψ') z =
        ψ'.hom ((singularChainsOf X).d n ((ComplexShape.up ℕ).prev n) z) :=
          dual_eval X ((ComplexShape.up ℕ).prev n) n ψ' z
      _ = cochainRead X n φ z := LinearMap.congr_fun hψ z
      _ = φ.val.hom z := rfl
  apply (class_zero_iff_boundary X n φ).mpr
  exact ⟨ψ',Subtype.ext he⟩

/-- The finite-dimensional rational topological detector is represented
by a genuinely closed singular rational chain. For each actual cocycle,
evaluation on the returned chain gives its prescribed quotient read. -/
theorem actual_singular_detector (X : TopCat) (n : ℕ)
    [FiniteDimensional ℚ (singularCohomologyOf X n)]
    (q : singularCohomologyOf X n →ₗ[ℚ] ℚ) :
    ∃ z : cycles X n, ∀ φ : cocycles X n,
      q (classOfCocycle X n φ) = φ.val.hom z := by
  exact every_detector_has_cycle _ (cochainRead X n) (classOfCocycle X n)
    (classOfCocycle_surj X n) (boundary_blind X n)
      (closed_blind_is_boundary X n) q

#print axioms actual_singular_detector
end GSTNativeSingularDetectorChain
