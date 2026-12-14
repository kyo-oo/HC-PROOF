import GSTOwnerPrimeJetCollision
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # One actual modular GST batch, all original sources

A single actual auxiliary cycle with the proposed modular high-jet
receipt yields an invertible rational matrix of actual original
read cycles. The original representatives are its inverse times the
read cycles. No rational approximation limit or denominator bound
on the auxiliary cycle is needed. -/
noncomputable section
namespace GSTOwnerPrimeNativeBatch
open scoped BigOperators Matrix
open GSTOwnerPrimeJetCollision

def receiptAddress {n c : ℕ} (hc : c ≤ n+1) (i : Fin c) : Fin (n+1) :=
  ⟨n-i.val,by omega⟩

def unitPacket (K : Type*) [Zero K] [One K] (c : ℕ) :
    Fin c → Fin c → K := fun i => Pi.single i 1

section Field
variable {K : Type*} [Field K]

theorem batch_coordinate (n c : ℕ) (hc : c ≤ n+1) (i j : Fin c) :
    highJets (R := K) n c (unitPacket K c) (receiptAddress hc j) i =
      jet (R := K) n (n-i.val) (1 : K) (receiptAddress hc j) := by
  rw [highJets_apply,Finset.sum_apply]
  have heq (k : Fin c) :
      jet (R := K) n (n-k.val) (unitPacket K c k) (receiptAddress hc j) i =
      jet (R := K) n (n-k.val) (unitPacket K c k i) (receiptAddress hc j) := by
    exact congrFun (jet_natural (R := K) (LinearMap.proj i : (Fin c → K) →ₗ[K] K) n (n-k.val) (unitPacket K c k))
      (receiptAddress hc j)
  simp_rw [heq]
  rw [Finset.sum_eq_single i]
  · simp [unitPacket]
  · intro k _ hk
    simp [unitPacket,Pi.single_eq_of_ne (Ne.symm hk)]
  · simp

theorem batch_diagonal (n c : ℕ) (hc : c ≤ n+1) (i : Fin c) :
    highJets (R := K) n c (unitPacket K c) (receiptAddress hc i) i = 1 := by
  rw [batch_coordinate]
  exact jet_unit_receipt n (n-i.val) _ 1

theorem batch_zero_below (n c : ℕ) (hc : c ≤ n+1) (i j : Fin c) (hji : j < i) :
    highJets (R := K) n c (unitPacket K c) (receiptAddress hc j) i = 0 := by
  rw [batch_coordinate]
  apply jet_zero_above
  change n-i.val < n-j.val
  have hh : j.val < i.val := hji
  omega

end Field

section Native
variable {A : Type*} [AddCommGroup A] [Module ℚ A]

/-- The box of actual native read columns need only reduce to an
upper triangular unit matrix. The integer determinant is therefore
nonzero and each rational target is an explicit native linear sum. -/
theorem source_of_modular_triangular_reads
    (ell c : ℕ) [Fact ell.Prime] (cl : A →ₗ[ℚ] (Fin c → ℚ))
    (Z : Fin c → A) (M : Matrix (Fin c) (Fin c) ℤ)
    (hcl : ∀ i j, cl (Z j) i = (M i j : ℚ))
    (hdiag : ∀ i, (M i i : ZMod ell) = 1)
    (htri : ∀ i j, j < i → (M i j : ZMod ell) = 0) :
    Function.Surjective cl := by
  let Mp : Matrix (Fin c) (Fin c) (ZMod ell) := (Int.castRingHom (ZMod ell)).mapMatrix M
  have hupper : Mp.IsUpperTriangular := by
    intro i j hij
    exact htri i j hij
  have hdet : Mp.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hupper]
    simp [Mp,hdiag]
  have hnonzero : M.det ≠ 0 := by
    intro h
    have he := (Int.castRingHom (ZMod ell)).map_det M
    rw [h,map_zero] at he
    change 0 = Mp.det at he
    rw [hdet] at he
    exact zero_ne_one he
  let Q : Matrix (Fin c) (Fin c) ℚ := (Int.castRingHom ℚ).mapMatrix M
  have hQ : Q.det ≠ 0 := by
    have he := (Int.castRingHom ℚ).map_det M
    change (M.det : ℚ) = Q.det at he
    rw [← he]
    exact_mod_cast hnonzero
  intro x
  let v := Q⁻¹ *ᵥ x
  refine ⟨∑ j, v j • Z j,?_⟩
  rw [map_sum]
  funext i
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hcl]
  have hh : Q *ᵥ v = x := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hQ),
      Matrix.one_mulVec]
  have he := congrFun hh i
  rw [Matrix.mulVec_apply] at he
  simpa [Q,dotProduct,mul_comm] using he

/-- One actual native cycle, represented here by its actual read
family, has only to match this modular batch receipt. We extract
every original rational target from a finite exact inverse matrix. -/
theorem universal_source_of_one_modular_jet_batch
    (ell n c : ℕ) [Fact ell.Prime] (hc : c ≤ n) -- positive jets only
    (cl : A →ₗ[ℚ] (Fin c → ℚ))
    (R : Fin (n+1) → A)
    (D : Fin (n+1) → Fin c → ℤ)
    (hcl : ∀ i j, cl (R i) j = (D i j : ℚ))
    (hmod : ∀ i j, (D i j : ZMod ell) =
      highJets (R := ZMod ell) n c (unitPacket (ZMod ell) c) i j) :
    Function.Surjective cl := by
  have hcn : c ≤ n+1 := by omega
  let M : Matrix (Fin c) (Fin c) ℤ := fun i j => D (receiptAddress hcn j) i
  apply source_of_modular_triangular_reads ell c cl
    (fun j => R (receiptAddress hcn j)) M
  · intro i j; exact hcl _ _
  · intro i
    change (D (receiptAddress hcn i) i : ZMod ell) = 1
    rw [hmod,batch_diagonal]
  · intro i j hij
    change (D (receiptAddress hcn j) i : ZMod ell) = 0
    rw [hmod,batch_zero_below n c hcn i j hij]

/-- A genuine primitive-open quotient, or a known native sector,
does not require a new original-X selector. The modular batch
supplies every quotient class and the *already native* old sector
supplies the exact difference. -/
theorem original_source_of_one_residual_jet_batch
    {H : Type*} [AddCommGroup H] [Module ℚ H]
    (ell n c : ℕ) [Fact ell.Prime] (hc : c ≤ n)
    (cl : A →ₗ[ℚ] H) (W : Submodule ℚ H)
    (hW : W ≤ LinearMap.range cl)
    (coord : (H ⧸ W) ≃ₗ[ℚ] (Fin c → ℚ))
    (R : Fin (n+1) → A) (D : Fin (n+1) → Fin c → ℤ)
    (hcl : ∀ i j, coord (W.mkQ (cl (R i))) j = (D i j : ℚ))
    (hmod : ∀ i j, (D i j : ZMod ell) =
      highJets (R := ZMod ell) n c (unitPacket (ZMod ell) c) i j) :
    Function.Surjective cl := by
  have hs := universal_source_of_one_modular_jet_batch ell n c hc
    (coord.toLinearMap.comp (W.mkQ.comp cl)) R D hcl hmod
  intro x
  obtain ⟨z,hz⟩ := hs (coord (W.mkQ x))
  have he : W.mkQ (cl z) = W.mkQ x := coord.injective hz
  have hdiff : x-cl z ∈ W := by
    apply (Submodule.Quotient.mk_eq_zero W).mp
    change W.mkQ (x-cl z) = 0
    rw [map_sub,he,sub_self]
  obtain ⟨y,hy⟩ := hW hdiff
  exact ⟨y+z,by rw [map_add,hy,sub_add_cancel]⟩

end Native

#print axioms batch_coordinate
#print axioms batch_diagonal
#print axioms batch_zero_below
#print axioms source_of_modular_triangular_reads
#print axioms universal_source_of_one_modular_jet_batch
#print axioms original_source_of_one_residual_jet_batch
end GSTOwnerPrimeNativeBatch
