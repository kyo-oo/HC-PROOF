import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-! The owner's finite genuine chain-coordinate navigation normalization:
when actual oriented codimension-one links meet two top support blocks
with opposite signs, their quotient reads exactly one unit coordinate
per navigation component. No geometry or q-source assumed. -/
noncomputable section
namespace GSTNativeDualBlockComponentQuotient
open scoped BigOperators
variable {V E C : Type*}

def atom (v:V) : V→₀ℚ := Finsupp.single v 1

def D (l r:E→V) : Submodule ℚ (V→₀ℚ) :=
  Submodule.span ℚ (Set.range (fun e=>atom (l e)-atom (r e)))

def δ (l r:E→V) : (E→₀ℚ)→ₗ[ℚ](V→₀ℚ) :=
  Finsupp.llift _ ℚ ℚ _ (fun e=>atom (l e)-atom (r e))

theorem delta_atom (l r:E→V) (e:E) :
    δ l r (atom e)=atom (l e)-atom (r e) := by
  simp [δ,atom]

theorem range_delta (l r:E→V) : LinearMap.range (δ l r)=D l r := by
  have h : (D l r).mkQ.comp (δ l r)=0 := by
    apply (Finsupp.llift _ ℚ ℚ _).symm.injective
    funext e
    simp only [Finsupp.llift_symm_apply,LinearMap.comp_apply,LinearMap.zero_apply]
    change (D l r).mkQ (δ l r (atom e))=0
    rw [delta_atom]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨e,rfl⟩)
  apply le_antisymm
  · rintro x ⟨y,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun h y)
  · apply Submodule.span_le.mpr
    rintro x ⟨e,rfl⟩
    exact ⟨atom e,delta_atom l r e⟩

inductive Nav (l r:E→V) : V→V→Prop
  | nil (v:V) : Nav l r v v
  | fwd (e:E) : Nav l r (l e) (r e)
  | rev (e:E) : Nav l r (r e) (l e)
  | concat {a b c:V} : Nav l r a b → Nav l r b c → Nav l r a c

theorem path_diff {l r:E→V} {a b:V} (h:Nav l r a b) : atom a-atom b∈D l r := by
  induction h with
  | nil v => simp
  | fwd e => exact Submodule.subset_span ⟨e,rfl⟩
  | rev e =>
    simpa only [neg_sub] using (D l r).neg_mem
      (Submodule.subset_span ⟨e,rfl⟩ : atom (l e)-atom (r e)∈D l r)
  | concat h1 h2 ih1 ih2 =>
    convert (D l r).add_mem ih1 ih2 using 1 <;> abel

def componentRead (c:V→C) : (V→₀ℚ)→ₗ[ℚ](C→₀ℚ) :=
  Finsupp.lmapDomain ℚ ℚ c

theorem componentRead_atom (c:V→C) (v:V) :
    componentRead c (atom v)=atom (c v) := by
  simp [componentRead,atom]

theorem component_kernel (l r:E→V) (c:V→C) (s:C→V)
    (hs:∀ i,c (s i)=i) (hpath:∀ v,Nav l r v (s (c v)))
    (hc:∀ e,c (l e)=c (r e)) :
    LinearMap.ker (componentRead c)=D l r := by
  let q := (D l r).mkQ
  let π := componentRead c
  let j := componentRead s
  have hsame : q.comp (j.comp π)=q := by
    apply (Finsupp.llift _ ℚ ℚ _).symm.injective
    funext v
    simp only [Finsupp.llift_symm_apply,LinearMap.comp_apply]
    change q (j (π (atom v)))=q (atom v)
    rw [show π (atom v)=atom (c v) from componentRead_atom c v,
      show j (atom (c v))=atom (s (c v)) from componentRead_atom s (c v)]
    have hh := (Submodule.Quotient.mk_eq_zero (D l r)).mpr (path_diff (hpath v))
    change q (atom v-atom (s (c v)))=0 at hh
    rw [map_sub,sub_eq_zero] at hh
    exact hh.symm
  apply le_antisymm
  · intro x hx
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change q x = 0
    have hh := LinearMap.congr_fun hsame x
    change π x=0 at hx
    simpa only [LinearMap.comp_apply,hx,map_zero] using hh.symm
  · apply Submodule.span_le.mpr
    rintro x ⟨e,rfl⟩
    change π (atom (l e)-atom (r e))=0
    rw [map_sub,show π (atom (l e))=atom (c (l e)) from componentRead_atom c (l e),
      show π (atom (r e))=atom (c (r e)) from componentRead_atom c (r e),hc,sub_self]

theorem component_surjective (c:V→C) (s:C→V) (hs:∀ i,c (s i)=i) :
    Function.Surjective (componentRead c) := by
  have h : (componentRead c).comp (componentRead s)=LinearMap.id := by
    apply (Finsupp.llift _ ℚ ℚ _).symm.injective
    funext i
    simp only [Finsupp.llift_symm_apply,LinearMap.comp_apply,LinearMap.id_apply]
    change componentRead c (componentRead s (atom i))=atom i
    rw [componentRead_atom,componentRead_atom,hs]
  intro y
  exact ⟨componentRead s y,LinearMap.congr_fun h y⟩

def component_quotient (l r:E→V) (c:V→C) (s:C→V)
    (hs:∀ i,c (s i)=i) (hpath:∀ v,Nav l r v (s (c v))) (hc:∀ e,c (l e)=c (r e)) :
    ((V→₀ℚ) ⧸ D l r) ≃ₗ[ℚ] (C→₀ℚ) := by
  rw [←component_kernel l r c s hs hpath hc]
  exact (componentRead c).quotKerEquivOfSurjective (component_surjective c s hs)

#print axioms range_delta
#print axioms component_kernel
#print axioms component_quotient
end GSTNativeDualBlockComponentQuotient
