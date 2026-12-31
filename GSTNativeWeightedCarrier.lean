import GSTPersistentDFoldCore
/-!
# Actual weighted carrier aggregate and invertible degree shear
The factor-divisibility construction in the 01:53 native research record
supplies the genuine carrier maps and independent degree receipt. This file
formalizes aggregate admission; it does not assert per-letter naturality or
universal Hodge source existence. Research draft, uncompiled.
-/
noncomputable section
namespace GSTNativeWeightedCarrier
open GSTPersistentDFold
variable {A H K I D J : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup K] [Module ℚ K]

def aggregate (N : J → Module.End ℚ A) (w : J →₀ ℚ) : Module.End ℚ A :=
  Finsupp.linearCombination ℚ N w

def rankOne {M : Type*} [AddCommGroup M] [Module ℚ M]
    (deg : M →ₗ[ℚ] ℚ) (v : M) : Module.End ℚ M where
  toFun x := deg x • v
  map_add' x y := by rw [map_add, add_smul]
  map_smul' r x := by
    simp [map_smul, smul_smul]

@[simp] theorem rankOne_apply {M : Type*} [AddCommGroup M] [Module ℚ M]
    (deg : M →ₗ[ℚ] ℚ) (v x : M) : rankOne deg v x = deg x • v := rfl

def program (F : A →ₗ[ℚ] H) (N : D → J → Module.End ℚ A)
    (w : D → J →₀ ℚ) (T : D → Module.End ℚ H) (z : D → I → A)
    (h : ∀ d x, F (aggregate (N d) (w d) x) = T d (F x)) : Program I D A H F where
  nativeFold d := aggregate (N d) (w d)
  bettiFold := T
  source := z
  naturality := h

theorem degree_natural (F : A →ₗ[ℚ] H) (deg : H →ₗ[ℚ] ℚ)
    (N : J → Module.End ℚ A) (w : J →₀ ℚ) (v : A)
    (h : ∀ x, aggregate N w x = deg (F x) • v) (x : A) :
    F (aggregate N w x) = rankOne deg (F v) (F x) := by
  rw [h, map_smul, rankOne_apply]

def shear {M : Type*} [AddCommGroup M] [Module ℚ M]
    (deg : M →ₗ[ℚ] ℚ) (v : M) : Module.End ℚ M :=
  LinearMap.id + rankOne deg v

@[simp] theorem shear_apply {M : Type*} [AddCommGroup M] [Module ℚ M]
    (deg : M →ₗ[ℚ] ℚ) (v x : M) :
    shear deg v x = x + deg x • v := rfl

theorem square_zero (deg : A →ₗ[ℚ] ℚ) (u : A) (h : deg u = 0) (x : A) :
    rankOne deg u (rankOne deg u x) = 0 := by
  simp [h]

theorem shear_comp (deg : A →ₗ[ℚ] ℚ) (u v : A) (hv : deg v = 0) (x : A) :
    shear deg u (shear deg v x) = shear deg (u+v) x := by
  simp only [shear_apply, map_add, map_smul, hv, smul_eq_mul, mul_zero, zero_smul, add_zero, smul_add]
  abel

theorem shear_inverse (deg : A →ₗ[ℚ] ℚ) (u : A) (hu : deg u = 0) (x : A) :
    shear deg (-u) (shear deg u x) = x ∧
    shear deg u (shear deg (-u) x) = x := by
  constructor
  · rw [shear_comp deg (-u) u hu, neg_add_cancel, shear_apply, smul_zero, add_zero]
  · have hneg : deg (-u) = 0 := by simp [hu]
    rw [shear_comp deg u (-u) hneg, add_neg_cancel, shear_apply, smul_zero, add_zero]

theorem anchor_shift (deg : A →ₗ[ℚ] ℚ) (u a : A) (ha : deg a = 1) :
    shear deg u a = a + u := by simp [ha]

theorem shear_natural (F : A →ₗ[ℚ] H) (deg : H →ₗ[ℚ] ℚ) (u x : A) :
    F (shear (deg.comp F) u x) = shear deg (F u) (F x) := by
  simp [map_add, map_smul]

theorem shear_closed (B : A →ₗ[ℚ] K) (deg : A →ₗ[ℚ] ℚ) (u x : A)
    (hu : B u = 0) (hx : B x = 0) : B (shear deg u x) = 0 := by
  simp [hu,hx,map_add,map_smul]

end GSTNativeWeightedCarrier
