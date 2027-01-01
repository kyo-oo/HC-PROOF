import GSTPermanentGeometryReserve

/-! Actual original-world D-fold receiver for a genuinely admitted foreign
cycle. This pays the two-memory return identity, not the construction
of a q-visible native crossing. -/
noncomputable section
namespace GSTNativeForeignMemoryReturn
open AlgebraicGeometry GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTNativeCodimensionCyclePresentation GSTCompactNativeCyclePresentation
open GSTClassicalHodgePointNormalForm GSTPersistentDFold GSTPersistentDFoldGraph
open GSTPermanentGeometryReserve

theorem foreign_birth_zero (k l : Chart) (hkl : k≠l)
    (Z : codimensionCycles l.1.X l.2) :
    birth k (encode l Z) = 0 := by
  classical
  letI : CompactSpace l.1.X := smoothProjectiveCompactSpace l.1
  let φ := presentationOfNativeCycle l.1.X l.2 Z
  change birth k (φ.sum (fun x q => Finsupp.single (some ⟨l,x⟩ : Address) q)) = 0
  rw [map_finsuppSum]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro x hx
  simp [birth,Finsupp.linearCombination_single,source,Ne.symm hkl]

variable {B₀ B₁ : Type*} [AddCommGroup B₀] [Module ℚ B₀] [AddCommGroup B₁] [Module ℚ B₁]

theorem exact_two_crossing (k l : Chart) (hkl : k≠l)
    (cl₀ : codimensionCycles k.1.X k.2 →ₗ[ℚ] B₀)
    (cl₁ : codimensionCycles l.1.X l.2 →ₗ[ℚ] B₁)
    (G : Crossing Address cl₀ cl₁) (F : Crossing Address cl₁ cl₀)
    (hG : G.birth=birth l) (hF : F.birth=birth k)
    (Z : codimensionCycles l.1.X l.2) :
    F.nativeStep (G.nativeStep (encode l Z,0,0)) =
      (encode l Z,F.nativeTransport Z,F.nativeFold (F.nativeTransport Z)) := by
  have hz := foreign_birth_zero k l hkl Z
  simp [Crossing.nativeStep,hG,hF,birth_encode,hz]

theorem previous_memory_return (k l : Chart) (hkl : k≠l)
    (cl₀ : codimensionCycles k.1.X k.2 →ₗ[ℚ] B₀)
    (cl₁ : codimensionCycles l.1.X l.2 →ₗ[ℚ] B₁)
    (G : Crossing Address cl₀ cl₁) (F : Crossing Address cl₁ cl₀)
    (hG : G.birth=birth l) (hF : F.birth=birth k)
    (Z : codimensionCycles l.1.X l.2) :
    cl₀ (F.nativeStep (G.nativeStep (encode l Z,0,0))).2.1 =
      F.bettiTransport (cl₁ Z) := by
  rw [exact_two_crossing k l hkl cl₀ cl₁ G F hG hF Z]
  exact F.transport_natural Z

#print axioms foreign_birth_zero
#print axioms exact_two_crossing
#print axioms previous_memory_return
end GSTNativeForeignMemoryReturn
