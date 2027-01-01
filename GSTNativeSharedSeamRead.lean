import GSTNativeFixedActualSeamRead

/-! Authentic overlap constraints on actual singular-cycle readbacks.
Independent read coefficients on a common genuine overlap force actual
restriction blindness. No formal tag is treated as geometric data. -/
noncomputable section
namespace GSTNativeSharedSeamRead
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeFiniteChainCalibration GSTNativeFixedActualSeamRead

theorem push_boundary {X Y:TopCat} (f:X⟶Y) (n:ℕ)
    (c:(singularChainsOf X).X (n+1)) :
    push f n ((singularChainsOf X).d (n+1) n c)=
      (singularChainsOf Y).d (n+1) n (push f (n+1) c) := by
  have h:=(((singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)).map f).comm (n+1) n
  exact (congrArg (fun k=>k.hom c) h).symm

def pullCocycle {X Y:TopCat} (f:X⟶Y) (n:ℕ) (φ:cocycles Y n) : cocycles X n := by
  let F:=wrapCochain X n ((cochainRead Y n φ).comp (push f n).hom)
  refine ⟨F,?_⟩
  change ModuleCat.Hom.hom ((dualShortComplex X n).g) F=0
  change (singularCochainsOf X).d n ((ComplexShape.up ℕ).next n) F=0
  rw [CochainComplex.next ℕ n]
  apply ModuleCat.hom_injective
  ext c
  rw [dual_eval X n (n+1)]
  change φ.val.hom (push f n ((singularChainsOf X).d (n+1) n c))=0
  rw [push_boundary,cocycle_boundary_vanishes]

theorem pull_read {X Y:TopCat} (f:X⟶Y) (n:ℕ) (φ:cocycles Y n)
    (c:(singularChainsOf X).X n) :
    cochainRead X n (pullCocycle f n φ) c=cochainRead Y n φ (push f n c) := rfl

theorem twisted_edge_reads {X Y U:TopCat} (j k:X⟶Y) (u v:U⟶X)
    (hfix:u≫j=v≫k) (n:ℕ) (φ:cocycles Y n) (ψ:cocycles X n) (a b:ℚ)
    (hj:∀ z:cycles X n,φ.val.hom (push j n z.val)=a*ψ.val.hom z.val)
    (hk:∀ z:cycles X n,φ.val.hom (push k n z.val)=b*ψ.val.hom z.val)
    (z:cycles U n) :
    a*ψ.val.hom (push u n z.val)=b*ψ.val.hom (push v n z.val) := by
  have hv:=hj (pushCycle u n z)
  have hw:=hk (pushCycle v n z)
  change φ.val.hom (push j n (push u n z.val))=a*ψ.val.hom (push u n z.val) at hv
  change φ.val.hom (push k n (push v n z.val))=b*ψ.val.hom (push v n z.val) at hw
  rw [←push_comp u j n z.val,hfix,push_comp v k n z.val] at hv
  exact hv.symm.trans hw

theorem unequal_common_overlap_blind {X Y U:TopCat} (j k:X⟶Y) (u:U⟶X)
    (hfix:u≫j=u≫k) (n:ℕ) (φ:cocycles Y n) (ψ:cocycles X n) (a b:ℚ)
    (hab:a≠b)
    (hj:∀ z:cycles X n,φ.val.hom (push j n z.val)=a*ψ.val.hom z.val)
    (hk:∀ z:cycles X n,φ.val.hom (push k n z.val)=b*ψ.val.hom z.val) :
    classOfCocycle U n (pullCocycle u n ψ)=0 := by
  apply closed_blind_is_boundary
  intro z
  have he:=twisted_edge_reads j k u u hfix n φ ψ a b hj hk z
  have hz:(a-b)*ψ.val.hom (push u n z.val)=0 := by linear_combination he
  rw [pull_read,cochainRead_apply]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab)

#print axioms twisted_edge_reads
#print axioms unequal_common_overlap_blind
end GSTNativeSharedSeamRead
