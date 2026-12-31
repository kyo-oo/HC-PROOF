import GSTNativeActualPencilScreen
import GSTNativeSchemeLocalUnitPulse

/-! The genuine rational point induces an algebra-valued actual chart
evaluation, with scalar agreement derived from the over-base identity. -/
noncomputable section
namespace GSTNativeActualPointScalar
open AlgebraicGeometry CategoryTheory
open GSTNativeActualPencilScreen GSTNativeSchemeLocalUnitPulse
variable {X : Scheme.{0}} {E : Type} [Field E]
theorem point_eval_scalar (f : X ⟶ Spec (.of E)) (p : Spec (.of E) ⟶ X)
    (hp : p ≫ f = 𝟙 _) (U : X.affineOpens)
    (h : p (IsLocalRing.closedPoint E) ∈ (U : X.Opens)) :
    (actualPointEval p U h).comp (nativeAffineScalar f U.1) = RingHom.id E := by
  let hU : (⊤ : (Spec (.of E) : Scheme).Opens) ≤ p ⁻¹ᵁ U.1 := by
    intro x hx
    have he : x = IsLocalRing.closedPoint E := Subsingleton.elim _ _
    change p x ∈ U.1
    rw [he]
    exact h
  have htop : (U.1 : X.Opens) ≤ f ⁻¹ᵁ ⊤ := by simp
  have he : f.appLE ⊤ U.1 htop ≫ p.appLE U.1 ⊤ hU =
      (p ≫ f).appLE ⊤ ⊤ (by simp) :=
    Scheme.Hom.appLE_comp_appLE p f ⊤ U.1 ⊤ htop hU
  rw [hp] at he
  have hid : Scheme.Hom.appLE (𝟙 (Spec (.of E) : Scheme)) (⊤ : (Spec (.of E) : Scheme).Opens) ⊤ le_rfl = 𝟙 _ := by simp [Scheme.Hom.appLE]
  rw [hid] at he
  ext a
  change (Scheme.ΓSpecIso (.of E)).hom
      (p.appLE U.1 ⊤ hU (f.appLE ⊤ U.1 htop ((Scheme.ΓSpecIso (.of E)).inv a))) = a
  have hh := congrArg (fun g => g ((Scheme.ΓSpecIso (.of E)).inv a)) he
  change p.appLE U.1 ⊤ hU (f.appLE ⊤ U.1 htop ((Scheme.ΓSpecIso (.of E)).inv a)) = _ at hh
  rw [hh]
  simp

def pointAlgHom (f : X ⟶ Spec (.of E)) (p : Spec (.of E) ⟶ X)
    (hp : p ≫ f = 𝟙 _) (U : X.affineOpens)
    (h : p (IsLocalRing.closedPoint E) ∈ (U : X.Opens)) :
    letI : Algebra E Γ(X,U.1) := (nativeAffineScalar f U.1).toAlgebra
    Γ(X,U.1) →ₐ[E] E := by
  letI : Algebra E Γ(X,U.1) := (nativeAffineScalar f U.1).toAlgebra
  exact ⟨actualPointEval p U h, fun a => DFunLike.congr_fun (point_eval_scalar f p hp U h) a⟩

#print axioms point_eval_scalar
end GSTNativeActualPointScalar
