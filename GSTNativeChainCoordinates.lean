import GSTNativeSimplicialChainBankLift
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! Exact finite support coordinates for the actual rational simplicial
chain module, not a substitute chain complex. -/
open CategoryTheory Simplicial Limits AlgebraicTopology SSet
open GSTNativeRestrictedRationalPrism GSTNativeSimplicialChainBankLift
noncomputable section
namespace GSTNativeChainCoordinates
abbrev C (X:SSet.{0}) (n:ℕ) := (rationalChains.obj X).X n

def toCoords (X:SSet.{0}) (n:ℕ) : C X n →ₗ[ℚ] (X _⦋n⦌ →₀ ℚ) :=
  (Sigma.desc (fun x:X _⦋n⦌ => ModuleCat.ofHom
    ((LinearMap.id:ℚ→ₗ[ℚ] ℚ).smulRight (Finsupp.single x (1:ℚ))))).hom

def fromCoords (X:SSet.{0}) (n:ℕ) : (X _⦋n⦌ →₀ ℚ) →ₗ[ℚ] C X n :=
  Finsupp.llift (C X n) ℚ ℚ _ (gen X n)

@[simp] theorem toCoords_gen (X:SSet.{0}) (n:ℕ) (x:X _⦋n⦌) :
    toCoords X n (gen X n x)=Finsupp.single x (1:ℚ) := by
  unfold toCoords gen SSet.ιChainComplex
  have hh : Sigma.ι (fun (_:X _⦋n⦌) => ModuleCat.of ℚ ℚ) x ≫
      Sigma.desc (fun y:X _⦋n⦌ => ModuleCat.ofHom ((LinearMap.id:ℚ→ₗ[ℚ] ℚ).smulRight (Finsupp.single y (1:ℚ)))) =
      ModuleCat.ofHom ((LinearMap.id:ℚ→ₗ[ℚ] ℚ).smulRight (Finsupp.single x (1:ℚ))) :=
    Sigma.ι_desc _ _
  exact (congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ (X _⦋n⦌ →₀ ℚ) => f.hom (1:ℚ)) hh).trans (by simp)

@[simp] theorem fromCoords_single (X:SSet.{0}) (n:ℕ) (x:X _⦋n⦌) :
    fromCoords X n (Finsupp.single x (1:ℚ))=gen X n x := by
  classical
  simp [fromCoords]

theorem to_from (X:SSet.{0}) (n:ℕ) : (toCoords X n).comp (fromCoords X n)=LinearMap.id := by
  apply (Finsupp.llift _ ℚ ℚ _).symm.injective
  funext x
  simp only [Finsupp.llift_symm_apply, LinearMap.comp_apply, fromCoords_single,toCoords_gen,LinearMap.id_apply]

theorem from_to (X:SSet.{0}) (n:ℕ) : (fromCoords X n).comp (toCoords X n)=LinearMap.id := by
  have h : ModuleCat.ofHom ((fromCoords X n).comp (toCoords X n)) = 𝟙 (C X n) := by
    apply Sigma.hom_ext
    intro x
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change fromCoords X n (toCoords X n (gen X n x)) = gen X n x
    rw [toCoords_gen,fromCoords_single]
  exact congrArg ModuleCat.Hom.hom h

def coordEquiv (X:SSet.{0}) (n:ℕ) : C X n ≃ₗ[ℚ] (X _⦋n⦌ →₀ ℚ) :=
  LinearEquiv.ofLinear (toCoords X n) (fromCoords X n) (to_from X n) (from_to X n)

theorem coordinate_map {X Y:SSet.{0}} (f:X⟶Y) (n:ℕ) :
    (toCoords Y n).comp ((rationalChains.map f).f n).hom =
    (Finsupp.lmapDomain ℚ ℚ (f.app (Opposite.op ⦋n⦌))).comp (toCoords X n) := by
  apply LinearMap.ext
  intro c
  have hc := LinearMap.congr_fun (from_to X n) c
  change fromCoords X n (toCoords X n c)=c at hc
  rw [←hc]
  let a := toCoords X n c
  change toCoords Y n (((rationalChains.map f).f n).hom (fromCoords X n a)) =
    Finsupp.mapDomain (f.app (Opposite.op ⦋n⦌)) (toCoords X n (fromCoords X n a))
  have h := LinearMap.congr_fun (to_from X n) a
  change toCoords X n (fromCoords X n a)=a at h
  rw [h]
  have hh :
      ((toCoords Y n).comp (((rationalChains.map f).f n).hom.comp (fromCoords X n))) =
      Finsupp.lmapDomain ℚ ℚ (f.app (Opposite.op ⦋n⦌)) := by
    apply (Finsupp.llift _ ℚ ℚ _).symm.injective
    funext x
    simp only [Finsupp.llift_symm_apply,LinearMap.comp_apply,fromCoords_single,gen_map,toCoords_gen,
      Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
  exact LinearMap.congr_fun hh a

#print axioms coordEquiv
#print axioms coordinate_map
end GSTNativeChainCoordinates
