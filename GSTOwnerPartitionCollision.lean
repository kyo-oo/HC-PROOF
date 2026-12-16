import GSTOwnerExoticSeamPath
import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# Ordered GST layer partitions and physical source coarsening

Different edges can contract different native residual subspaces.
An open boundary between two distinct discriminant worlds carries
only the lower-image seam; a closed boundary within the same world
carries the full original residual. The path and its inverse are
the original GST cardinal machinery.
-/
noncomputable section
open scoped BigOperators
namespace GSTOwnerPartitionCollision
open GSTOwnerExoticSeamPath

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def edgeDeposit (n : ℕ) (L : Fin n → Submodule ℚ V) :
    (∀ i, L i) →ₗ[ℚ] (Fin (n+1) → V) :=
  (depositLinear n).comp (LinearMap.pi fun i => (L i).subtype.comp (LinearMap.proj i))

def edgeSeam (n : ℕ) (L : Fin n → Submodule ℚ V) :
    Submodule ℚ (Fin (n+1) → V) :=
  LinearMap.range (edgeDeposit n L)

@[simp] theorem edgeDeposit_apply (n : ℕ) (L : Fin n → Submodule ℚ V) (v : ∀ i, L i) :
    edgeDeposit n L v = deposit n (fun i => (v i).val) := rfl

theorem edgeDeposit_injective (n : ℕ) (L : Fin n → Submodule ℚ V) :
    Function.Injective (edgeDeposit n L) := by
  intro a b h
  have h' := deposit_injective n (by simpa only [edgeDeposit_apply] using h)
  funext i
  exact Subtype.ext (congrFun h' i)

theorem edgeSeam_mono (n : ℕ) {L K : Fin n → Submodule ℚ V} (h : ∀ i, L i ≤ K i) :
    edgeSeam n L ≤ edgeSeam n K := by
  rintro _ ⟨v,rfl⟩
  exact ⟨fun i => ⟨(v i).val,h i (v i).prop⟩,rfl⟩

theorem path_mem_edge_iff (n : ℕ) (L : Fin n → Submodule ℚ V) (v : Fin n → V) :
    deposit n v ∈ edgeSeam n L ↔ ∀ i, v i ∈ L i := by
  constructor
  · rintro ⟨w,hw⟩
    rw [edgeDeposit_apply] at hw
    have h := deposit_injective n hw
    intro i
    rw [← congrFun h i]
    exact (w i).prop
  · intro h
    exact ⟨fun i => ⟨v i,h i⟩,rfl⟩

/-- Equality of two seam classes is exactly equality of every edge
label in its own quotient; the full-space vertex charge cannot
cancel independent residuals. -/
theorem edge_class_eq_iff (n : ℕ) (L : Fin n → Submodule ℚ V)
    (u v : Fin n → V) :
    (edgeSeam n L).mkQ (deposit n u) = (edgeSeam n L).mkQ (deposit n v) ↔
      ∀ i, (L i).mkQ (u i) = (L i).mkQ (v i) := by
  constructor
  · intro h
    have hz : deposit n (u-v) ∈ edgeSeam n L := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (edgeSeam n L).mkQ (depositLinear n (u-v)) = 0
      rw [map_sub,map_sub]
      change (edgeSeam n L).mkQ (deposit n u) -
        (edgeSeam n L).mkQ (deposit n v) = 0
      rw [h,sub_self]
    have hmem := (path_mem_edge_iff n L (u-v)).mp hz
    intro i
    have hq := (Submodule.Quotient.mk_eq_zero (L i)).mpr (hmem i)
    change (L i).mkQ (u i-v i) = 0 at hq
    rw [map_sub] at hq
    exact sub_eq_zero.mp hq
  · intro h
    apply sub_eq_zero.mp
    rw [← map_sub]
    change (edgeSeam n L).mkQ (depositLinear n u - depositLinear n v) = 0
    rw [← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply (path_mem_edge_iff n L (u-v)).mpr
    intro i
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (L i).mkQ (u i-v i)=0
    rw [map_sub,h i,sub_self]

theorem edgeSeam_rank [FiniteDimensional ℚ V] (n : ℕ)
    (L : Fin n → Submodule ℚ V) :
    Module.finrank ℚ (edgeSeam n L) = ∑ i, Module.finrank ℚ (L i) := by
  unfold edgeSeam
  rw [LinearMap.finrank_range_of_inj (edgeDeposit_injective n L)]
  rw [Module.finrank_pi_fintype]

/-- Exact quotient rank for heterogeneous seam images. This is an
all-cardinal theorem and includes empty/open/closed partitions. -/
theorem quotient_rank [FiniteDimensional ℚ V] (n : ℕ)
    (L : Fin n → Submodule ℚ V) :
    Module.finrank ℚ ((Fin (n+1) → V) ⧸ edgeSeam n L) =
      Module.finrank ℚ V + ∑ i, Module.finrank ℚ (V ⧸ L i) := by
  have h := (edgeSeam n L).finrank_quotient_add_finrank
  rw [edgeSeam_rank,Module.finrank_pi_fintype] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  change Module.finrank ℚ ((Fin (n+1) → V) ⧸ edgeSeam n L) +
    (∑ i, Module.finrank ℚ (L i)) = (n+1)*Module.finrank ℚ V at h
  have hh : (∑ i : Fin n, Module.finrank ℚ (V ⧸ L i)) +
      (∑ i : Fin n, Module.finrank ℚ (L i)) = n*Module.finrank ℚ V := by
    rw [← Finset.sum_add_distrib]
    simp only [Submodule.finrank_quotient_add_finrank,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rfl
  rw [Nat.add_mul,one_mul] at h
  omega

/-- A fixed root charge and the independently readable signed path
give an exact coordinate system before taking any source quotient. -/
def rootDeposit (n : ℕ) : V →ₗ[ℚ] (Fin (n+1) → V) :=
  LinearMap.single ℚ (fun _ => V) (Fin.last n)

def assemble (n : ℕ) : (V × (Fin n → V)) →ₗ[ℚ] (Fin (n+1) → V) :=
  (rootDeposit n).comp (LinearMap.fst ℚ V (Fin n → V)) +
    (depositLinear n).comp (LinearMap.snd ℚ V (Fin n → V))

@[simp] theorem assemble_apply (n : ℕ) (c : V) (v : Fin n → V) :
    assemble n (c,v) = rootDeposit n c + deposit n v := rfl

theorem root_charge (n : ℕ) (c : V) :
    totalCharge n (rootDeposit n c) = c := by
  simp [totalCharge,rootDeposit,LinearMap.single_apply]

theorem assemble_charge (n : ℕ) (c : V) (v : Fin n → V) :
    totalCharge n (assemble n (c,v)) = c := by
  rw [assemble_apply,map_add,root_charge]
  change c + (∑ i, deposit n v i) = c
  rw [deposit_sum_zero,add_zero]

theorem assemble_injective (n : ℕ) : Function.Injective (assemble (V := V) n) := by
  rintro ⟨c,u⟩ ⟨d,v⟩ h
  have hc : c=d := by
    simpa only [assemble_charge] using congrArg (totalCharge n) h
  have hv : u=v := by
    apply deposit_injective n
    rw [assemble_apply,assemble_apply,hc] at h
    exact add_left_cancel h
  exact Prod.ext hc hv

theorem assemble_surjective (n : ℕ) : Function.Surjective (assemble (V := V) n) := by
  intro w
  let c := totalCharge n w
  let w₀ := w-rootDeposit n c
  have hz : totalCharge n w₀ = 0 := by
    rw [show w₀=w-rootDeposit n c by rfl,map_sub,root_charge,sub_self]
  refine ⟨(c,read n w₀),?_⟩
  rw [assemble_apply,deposit_read_of_sum_zero n w₀ hz]
  change rootDeposit n c + (w-rootDeposit n c) = w
  abel

def assemblyEquiv (n : ℕ) : (V × (Fin n → V)) ≃ₗ[ℚ] (Fin (n+1) → V) :=
  LinearEquiv.ofBijective (assemble n) ⟨assemble_injective n,assemble_surjective n⟩

theorem assemble_mem_seam_iff (n : ℕ) (L : Fin n → Submodule ℚ V)
    (c : V) (v : Fin n → V) :
    assemble n (c,v) ∈ edgeSeam n L ↔ c=0 ∧ ∀ i, v i ∈ L i := by
  constructor
  · rintro ⟨w,hw⟩
    have he : assemble n (0,fun i => (w i).val) = assemble n (c,v) := by
      rw [assemble_apply,map_zero,zero_add]
      exact hw
    have hp := assemble_injective n he
    refine ⟨(congrArg Prod.fst hp).symm,?_⟩
    intro i
    have hi : (w i).val = v i := congrFun (congrArg Prod.snd hp) i
    rw [← hi]
    exact (w i).prop
  · rintro ⟨rfl,h⟩
    rw [assemble_apply,map_zero,zero_add]
    exact (path_mem_edge_iff n L v).mpr h

def labelQuot (n : ℕ) (L : Fin n → Submodule ℚ V) :
    (V × (Fin n → V)) →ₗ[ℚ] V × (∀ i, V ⧸ L i) :=
  (LinearMap.fst ℚ V (Fin n → V)).prod
    ((LinearMap.pi fun i => (L i).mkQ.comp (LinearMap.proj i)).comp
      (LinearMap.snd ℚ V (Fin n → V)))

@[simp] theorem labelQuot_apply (n : ℕ) (L : Fin n → Submodule ℚ V)
    (c : V) (v : Fin n → V) :
    labelQuot n L (c,v) = (c,fun i => (L i).mkQ (v i)) := rfl

theorem labelQuot_surjective (n : ℕ) (L : Fin n → Submodule ℚ V) :
    Function.Surjective (labelQuot n L) := by
  rintro ⟨c,v⟩
  choose w hw using fun i => (L i).mkQ_surjective (v i)
  exact ⟨(c,w),Prod.ext rfl (funext hw)⟩

def quotientCoordinates (n : ℕ) (L : Fin n → Submodule ℚ V) :
    (Fin (n+1) → V) →ₗ[ℚ] V × (∀ i, V ⧸ L i) :=
  (labelQuot n L).comp (assemblyEquiv n).symm.toLinearMap

theorem quotientCoordinates_assemble (n : ℕ) (L : Fin n → Submodule ℚ V)
    (c : V) (v : Fin n → V) :
    quotientCoordinates n L (assemble n (c,v)) = (c,fun i => (L i).mkQ (v i)) := by
  change labelQuot n L ((assemblyEquiv n).symm ((assemblyEquiv n) (c,v))) = _
  rw [LinearEquiv.symm_apply_apply,labelQuot_apply]

theorem quotientCoordinates_surjective (n : ℕ) (L : Fin n → Submodule ℚ V) :
    Function.Surjective (quotientCoordinates n L) :=
  (labelQuot_surjective n L).comp (assemblyEquiv n).symm.surjective

theorem quotientCoordinates_kernel (n : ℕ) (L : Fin n → Submodule ℚ V) :
    LinearMap.ker (quotientCoordinates n L) = edgeSeam n L := by
  ext w
  obtain ⟨⟨c,v⟩,rfl⟩ := assemble_surjective n w
  rw [LinearMap.mem_ker,quotientCoordinates_assemble,assemble_mem_seam_iff]
  constructor
  · intro h
    refine ⟨congrArg Prod.fst h,?_⟩
    intro i
    exact (Submodule.Quotient.mk_eq_zero (L i)).mp (congrFun (congrArg Prod.snd h) i)
  · rintro ⟨rfl,h⟩
    exact Prod.ext rfl (funext fun i => (Submodule.Quotient.mk_eq_zero (L i)).mpr (h i))

/-- Exact coordinate return for every grouped geometry, including
infinite-dimensional actual Chow spaces. No rank hypothesis at all. -/
def exactPartitionEquiv (n : ℕ) (L : Fin n → Submodule ℚ V) :
    ((Fin (n+1) → V) ⧸ edgeSeam n L) ≃ₗ[ℚ] V × (∀ i, V ⧸ L i) :=
  (Submodule.quotEquivOfEq _ _ (quotientCoordinates_kernel n L).symm).trans
    ((quotientCoordinates n L).quotKerEquivOfSurjective (quotientCoordinates_surjective n L))

theorem exactPartitionEquiv_apply (n : ℕ) (L : Fin n → Submodule ℚ V)
    (c : V) (v : Fin n → V) :
    exactPartitionEquiv n L ((edgeSeam n L).mkQ (assemble n (c,v))) =
      (c,fun i => (L i).mkQ (v i)) := by
  unfold exactPartitionEquiv
  rw [LinearEquiv.trans_apply]
  change (quotientCoordinates n L).quotKerEquivOfSurjective _ ((Submodule.quotEquivOfEq _ _
    (quotientCoordinates_kernel n L).symm) (Submodule.Quotient.mk _)) = _
  rw [Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]
  exact quotientCoordinates_assemble n L c v

/-- The set of surviving open boundaries in the physical partition.
A closed edge has the full original label as its seam. -/
def partitionEdges (n : ℕ) (L : Submodule ℚ V) (openEdges : Finset (Fin n)) :
    Fin n → Submodule ℚ V := fun i => if i ∈ openEdges then L else ⊤

theorem partition_rank [FiniteDimensional ℚ V] (n : ℕ) (L : Submodule ℚ V)
    (openEdges : Finset (Fin n)) :
    Module.finrank ℚ ((Fin (n+1) → V) ⧸ edgeSeam n (partitionEdges n L openEdges)) =
      Module.finrank ℚ V + openEdges.card * Module.finrank ℚ (V ⧸ L) := by
  rw [quotient_rank]
  have hz : Module.finrank ℚ (V ⧸ (⊤ : Submodule ℚ V)) = 0 := by
    rw [Submodule.finrank_quotient,finrank_top,Nat.sub_self]
  have h : (∑ i : Fin n, Module.finrank ℚ (V ⧸ partitionEdges n L openEdges i)) =
      ∑ i : Fin n, if i ∈ openEdges then Module.finrank ℚ (V ⧸ L) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i∈openEdges
    · rw [show partitionEdges n L openEdges i = L by simp [partitionEdges,hi],if_pos hi]
    · rw [show partitionEdges n L openEdges i = ⊤ by simp [partitionEdges,hi],if_neg hi,hz]
  rw [h]
  rw [← Finset.sum_filter]
  simp

theorem partition_coarsening_le (n : ℕ) (L : Submodule ℚ V)
    {s t : Finset (Fin n)} (hst : t ⊆ s) :
    edgeSeam n (partitionEdges n L s) ≤ edgeSeam n (partitionEdges n L t) := by
  apply edgeSeam_mono
  intro i
  by_cases ht : i∈t
  · simp [partitionEdges,ht,hst ht]
  · simp [partitionEdges,ht]

def coarsen (n : ℕ) (L : Submodule ℚ V)
    {s t : Finset (Fin n)} (hst : t ⊆ s) :
    ((Fin (n+1) → V) ⧸ edgeSeam n (partitionEdges n L s)) →ₗ[ℚ]
      ((Fin (n+1) → V) ⧸ edgeSeam n (partitionEdges n L t)) :=
  Submodule.factor (partition_coarsening_le n L hst)

theorem coarsen_surjective (n : ℕ) (L : Submodule ℚ V)
    {s t : Finset (Fin n)} (hst : t ⊆ s) :
    Function.Surjective (coarsen n L hst) :=
  Submodule.factor_surjective (partition_coarsening_le n L hst)

theorem coarsen_comp (n : ℕ) (L : Submodule ℚ V)
    {s t u : Finset (Fin n)} (hst : t ⊆ s) (htu : u ⊆ t) :
    (coarsen n L htu).comp (coarsen n L hst) = coarsen n L (htu.trans hst) := by
  exact Submodule.factor_comp (partition_coarsening_le n L hst)
    (partition_coarsening_le n L htu)

/-- Every closed boundary is one independent original primitive
quotient. Different grouping orders produce the same composite. -/
theorem coarsening_kernel_rank [FiniteDimensional ℚ V] (n : ℕ)
    (L : Submodule ℚ V) {s t : Finset (Fin n)} (hst : t ⊆ s) :
    Module.finrank ℚ (LinearMap.ker (coarsen n L hst)) =
      (s.card-t.card) * Module.finrank ℚ (V ⧸ L) := by
  have h := (coarsen n L hst).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (coarsen_surjective n L hst),finrank_top,
    partition_rank,partition_rank] at h
  have hc := Finset.card_le_card hst
  have hm := congrArg (fun a : ℕ => a * Module.finrank ℚ (V ⧸ L))
    (Nat.sub_add_cancel hc)
  rw [Nat.add_mul] at hm
  omega

#print axioms edgeDeposit_injective
#print axioms edgeSeam_mono
#print axioms path_mem_edge_iff
#print axioms edge_class_eq_iff
#print axioms edgeSeam_rank
#print axioms quotient_rank
#print axioms assemble_injective
#print axioms assemble_surjective
#print axioms quotientCoordinates_kernel
#print axioms exactPartitionEquiv_apply
#print axioms partition_rank
#print axioms partition_coarsening_le
#print axioms coarsen_surjective
#print axioms coarsen_comp
#print axioms coarsening_kernel_rank
end GSTOwnerPartitionCollision
