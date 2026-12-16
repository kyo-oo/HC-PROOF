import GSTOwnerExoticSeamPath
import GSTOwnerNumericalStage2G
import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# GST source-sensitive primitive cardinal collision

The moving discriminant contracts only the lower-seam image in the
original defect, while the repeated discriminant contracts its whole
signed path. The exact signed charge is the owner's path construction,
not a new artificial source map. This module checks the algebraic
comparison and source return; the projective realization is separate.
-/
noncomputable section
open scoped BigOperators
namespace GSTOwnerPrimitiveCollision
open GSTOwnerExoticSeamPath

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Actual edge labels come from a subspace of the original defect.
The vertices remain in the original defect, not in a smaller fake chart. -/
def lowerDeposit (n : ℕ) (L : Submodule ℚ V) :
    (Fin n → L) →ₗ[ℚ] (Fin (n+1) → V) :=
  (depositLinear n).comp (LinearMap.pi fun i => L.subtype.comp (LinearMap.proj i))

def lowerSeam (n : ℕ) (L : Submodule ℚ V) : Submodule ℚ (Fin (n+1) → V) :=
  LinearMap.range (lowerDeposit n L)

@[simp] theorem lowerDeposit_apply (n : ℕ) (L : Submodule ℚ V) (v : Fin n → L) :
    lowerDeposit n L v = deposit n (fun i => (v i).val) := rfl

theorem lowerDeposit_injective (n : ℕ) (L : Submodule ℚ V) :
    Function.Injective (lowerDeposit n L) := by
  intro a b h
  have h' := deposit_injective n (by simpa only [lowerDeposit_apply] using h)
  funext i
  exact Subtype.ext (congrFun h' i)

theorem lowerSeam_rank [FiniteDimensional ℚ V] (n : ℕ) (L : Submodule ℚ V) :
    Module.finrank ℚ (lowerSeam n L) = n * Module.finrank ℚ L := by
  unfold lowerSeam
  rw [LinearMap.finrank_range_of_inj (lowerDeposit_injective n L)]
  simp [Module.finrank_pi_fintype]

theorem lowerSeam_mono (n : ℕ) {L K : Submodule ℚ V} (h : L ≤ K) :
    lowerSeam n L ≤ lowerSeam n K := by
  rintro _ ⟨v,rfl⟩
  refine ⟨fun i => ⟨(v i).val,h (v i).prop⟩,?_⟩
  simp only [lowerDeposit_apply]

theorem lowerSeam_top (n : ℕ) : lowerSeam n (⊤ : Submodule ℚ V) =
    LinearMap.ker (totalCharge n) := by
  rw [← range_path_eq_zero_charge]
  ext w
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨fun i => (v i).val,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨fun i => ⟨v i,Submodule.mem_top⟩,rfl⟩

/-- A signed wave belongs to the moving seam iff every actual edge
label belongs to the lower image. In particular the primitive
quotient is not lost through a hidden cancellation of vertex labels. -/
theorem path_mem_lower_iff (n : ℕ) (L : Submodule ℚ V) (v : Fin n → V) :
    deposit n v ∈ lowerSeam n L ↔ ∀ i, v i ∈ L := by
  constructor
  · rintro ⟨w,hw⟩
    rw [lowerDeposit_apply] at hw
    have h := deposit_injective n hw
    intro i
    rw [← congrFun h i]
    exact (w i).prop
  · intro h
    exact ⟨fun i => ⟨v i,h i⟩,rfl⟩

/-- Exact defect count on the moving chart: one total-charge copy
and one primitive residual copy per physical interior. -/
theorem moving_rank [FiniteDimensional ℚ V] (n : ℕ) (L : Submodule ℚ V) :
    Module.finrank ℚ ((Fin (n+1) → V) ⧸ lowerSeam n L) =
      Module.finrank ℚ V + n * Module.finrank ℚ (V ⧸ L) := by
  have h := (lowerSeam n L).finrank_quotient_add_finrank
  have hl := L.finrank_quotient_add_finrank
  rw [lowerSeam_rank,Module.finrank_pi_fintype] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hm := congrArg (fun a : ℕ => n*a) hl
  rw [Nat.mul_add] at hm
  change Module.finrank ℚ ((Fin (n+1) → V) ⧸ lowerSeam n L) + n * Module.finrank ℚ L = (n+1) * Module.finrank ℚ V at h
  rw [Nat.add_mul,one_mul] at h
  omega

theorem central_rank [FiniteDimensional ℚ V] (n : ℕ) :
    Module.finrank ℚ ((Fin (n+1) → V) ⧸ lowerSeam n (⊤ : Submodule ℚ V)) =
      Module.finrank ℚ V := by
  rw [moving_rank]
  have hz : Module.finrank ℚ (V ⧸ (⊤ : Submodule ℚ V)) = 0 := by
    rw [Submodule.finrank_quotient,finrank_top,Nat.sub_self]
  rw [hz,Nat.mul_zero,Nat.add_zero]

/-- The central quotient of the moving chart exists by inclusion of
the actual seam images. It is surjective even for infinite V. -/
def collision (n : ℕ) (L : Submodule ℚ V) :
    ((Fin (n+1) → V) ⧸ lowerSeam n L) →ₗ[ℚ]
      ((Fin (n+1) → V) ⧸ lowerSeam n (⊤ : Submodule ℚ V)) :=
  Submodule.factor (lowerSeam_mono n le_top)

theorem collision_surjective (n : ℕ) (L : Submodule ℚ V) :
    Function.Surjective (collision n L) :=
  Submodule.factor_surjective (lowerSeam_mono n le_top)

/-- Exactly n copies of the quotient by the lower seam disappear in
the collision; no assumption that the lower image is algebraic. -/
theorem collision_kernel_rank [FiniteDimensional ℚ V] (n : ℕ) (L : Submodule ℚ V) :
    Module.finrank ℚ (LinearMap.ker (collision n L)) =
      n * Module.finrank ℚ (V ⧸ L) := by
  have h := (collision n L).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (collision_surjective n L),finrank_top,
    central_rank,moving_rank] at h
  omega

/-- A single bound on jumps at unbounded cardinal levels forces
the entire primitive residual to vanish. The bound is a real
geometric input, not furnished by the finite linear computation. -/
theorem primitive_complete_of_bounded_jumps [FiniteDimensional ℚ V]
    (L : Submodule ℚ V) (C : ℕ)
    (h : Module.finrank ℚ (LinearMap.ker (collision (C+1) L)) ≤ C) : L = ⊤ := by
  rw [collision_kernel_rank] at h
  have hz : Module.finrank ℚ (V ⧸ L) = 0 := by
    by_contra hn
    have hp : 1 ≤ Module.finrank ℚ (V ⧸ L) := Nat.one_le_iff_ne_zero.mpr hn
    have hc := Nat.mul_le_mul_left (C+1) hp
    rw [Nat.mul_one] at hc
    omega
  have : Subsingleton (V ⧸ L) := Module.finrank_zero_iff.mp hz
  apply top_unique
  intro x _
  exact (Submodule.Quotient.mk_eq_zero L).mp (Subsingleton.elim (L.mkQ x) 0)

section NativeReturn
variable {A B : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup B] [Module ℚ B]

/-- Source return after lower seam removal: only representatives of
true lower directions, and not the marked target, are needed. -/
theorem source_of_primitive_and_lower
    (cl : A →ₗ[ℚ] V) (L : B →ₗ[ℚ] V)
    (hprim : LinearMap.range cl ⊔ LinearMap.range L = ⊤)
    (hlower : LinearMap.range L ≤ LinearMap.range cl) :
    Function.Surjective cl := by
  rw [sup_eq_left.mpr hlower] at hprim
  exact LinearMap.range_eq_top.mp hprim

theorem source_of_quotient_and_lower
    (cl : A →ₗ[ℚ] V) (L : Submodule ℚ V)
    (hprim : Function.Surjective (L.mkQ.comp cl))
    (hlower : L ≤ LinearMap.range cl) (x : V) :
    ∃ a b : A, cl b ∈ L ∧ cl (a+b) = x := by
  obtain ⟨a,ha⟩ := hprim (L.mkQ x)
  have hb : x-cl a ∈ L := by
    apply (Submodule.Quotient.mk_eq_zero L).mp
    change L.mkQ (x-cl a)=0
    rw [map_sub,← LinearMap.comp_apply,ha,sub_self]
  obtain ⟨b,hb'⟩ := hlower hb
  refine ⟨a,b,?_,?_⟩
  · rwa [hb']
  · rw [map_add,hb']; abel

/-- Lower quotient completeness is exactly a span by native classes
and lower images; it is not a new notion of original source. -/
theorem native_sup_of_lower_defect_top
    (cl : A →ₗ[ℚ] V) (up : B →ₗ[ℚ] V)
    (h : LinearMap.range ((LinearMap.range cl).mkQ.comp up) = ⊤) :
    LinearMap.range cl ⊔ LinearMap.range up = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y,hy⟩ := LinearMap.range_eq_top.mp h ((LinearMap.range cl).mkQ x)
  have hx : x-up y ∈ LinearMap.range cl := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (LinearMap.range cl).mkQ (x-up y) = 0
    rw [map_sub,← LinearMap.comp_apply,hy,sub_self]
  exact Submodule.mem_sup.mpr ⟨x-up y,hx,up y,⟨y,rfl⟩,sub_add_cancel _ _⟩

end NativeReturn

section Graded
variable {X A : ℕ → Type*}
  [∀ p, AddCommGroup (X p)] [∀ p, Module ℚ (X p)]
  [∀ p, AddCommGroup (A p)] [∀ p, Module ℚ (A p)]

/-- Primitive quotient completeness in each weight suffices for genuine
all-weight source existence by recursive multiplication. The lower
source is built, rather than being presumed at all weights. -/
theorem graded_source_return
    (cl : ∀ p, A p →ₗ[ℚ] X p)
    (up : ∀ p, X p →ₗ[ℚ] X (p+1))
    (upNative : ∀ p, A p →ₗ[ℚ] A (p+1))
    (hnat : ∀ p a, cl (p+1) (upNative p a) = up p (cl p a))
    (hzero : Function.Surjective (cl 0))
    (hprim : ∀ p, LinearMap.range (cl (p+1)) ⊔ LinearMap.range (up p) = ⊤) :
    ∀ p, Function.Surjective (cl p) := by
  intro p
  induction p with
  | zero => exact hzero
  | succ p ih =>
    apply source_of_primitive_and_lower (cl (p+1)) (up p) (hprim p)
    rintro _ ⟨x,rfl⟩
    obtain ⟨a,rfl⟩ := ih x
    exact ⟨upNative p a,hnat p a⟩

/-- Actual graded birth by the bounded cardinal jump test. The
finite coefficient bound is required on the moving-to-central kernel
at only C+1 layers, not at infinitely many dimensions. -/
theorem graded_source_of_bounded_collisions
    (cl : ∀ p, A p →ₗ[ℚ] X p)
    (up : ∀ p, X p →ₗ[ℚ] X (p+1))
    (upNative : ∀ p, A p →ₗ[ℚ] A (p+1))
    (hnat : ∀ p a, cl (p+1) (upNative p a) = up p (cl p a))
    (hzero : Function.Surjective (cl 0))
    (hfin : ∀ p, FiniteDimensional ℚ (X p))
    (C : ℕ → ℕ)
    (hbound : ∀ p,
      Module.finrank ℚ (LinearMap.ker (collision (C p+1)
        (LinearMap.range ((LinearMap.range (cl (p+1))).mkQ.comp (up p))))) ≤ C p) :
    ∀ p, Function.Surjective (cl p) := by
  apply graded_source_return cl up upNative hnat hzero
  intro p
  let _ := hfin (p+1)
  apply native_sup_of_lower_defect_top
  exact primitive_complete_of_bounded_jumps _ (C p) (hbound p)

end Graded

section Chart
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTOwnerNumericalStage2G

/-- The same original family, in its exact codimensionCycles and
rational Hodge fiber. Source existence is returned weight by weight
by multiplication and the actual original cycle-class square. -/
theorem chart_family_of_bounded_collisions
    {Y : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData Y)
    (hclass : ∀ p z, H.cycleClass p z ∈ Fiber H p)
    (up : ∀ p, Fiber H p →ₗ[ℚ] Fiber H (p+1))
    (upNative : ∀ p, codimensionCycles Y.X p →ₗ[ℚ] codimensionCycles Y.X (p+1))
    (hnat : ∀ p a, nativeClass H (p+1) (hclass (p+1)) (upNative p a) =
      up p (nativeClass H p (hclass p) a))
    (hzero : Function.Surjective (nativeClass H 0 (hclass 0)))
    (hfin : ∀ p, FiniteDimensional ℚ (Fiber H p))
    (C : ℕ → ℕ)
    (hbound : ∀ p,
      Module.finrank ℚ (LinearMap.ker (collision (C p+1)
        (LinearMap.range
          ((LinearMap.range (nativeClass H (p+1) (hclass (p+1)))).mkQ.comp (up p))))) ≤ C p) :
    BigradedBettiHodgeStatement Y H := by
  have hs := graded_source_of_bounded_collisions
    (fun p => nativeClass H p (hclass p)) up upNative hnat hzero hfin C hbound
  intro p x hx
  obtain ⟨a,ha⟩ := hs p ⟨x,hx⟩
  exact ⟨a,congrArg Subtype.val ha⟩

end Chart

#print axioms lowerDeposit_injective
#print axioms lowerSeam_rank
#print axioms lowerSeam_mono
#print axioms path_mem_lower_iff
#print axioms moving_rank
#print axioms collision_surjective
#print axioms collision_kernel_rank
#print axioms primitive_complete_of_bounded_jumps
#print axioms source_of_primitive_and_lower
#print axioms source_of_quotient_and_lower
#print axioms native_sup_of_lower_defect_top
#print axioms graded_source_return
#print axioms graded_source_of_bounded_collisions
#print axioms chart_family_of_bounded_collisions
end GSTOwnerPrimitiveCollision
