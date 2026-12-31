import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.Order.KrullDimension
import Mathlib.LinearAlgebra.Dimension.Finite

/-! The actual self-product reindexing needed by the graph-precomposition
route. No abstract replacement correspondence is introduced: the existing
closed embedded scheme T stays fixed and only the left placement is twisted.
This geometry is independent of the much larger GST Hodge/naturality imports. -/
noncomputable section
namespace GSTNativeGraphPrecomposeGeometry
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
variable {X S T : Scheme.{u}}
variable (s : X ⟶ S) (f g : X ⟶ X)
variable (hf : f ≫ s = s) (hg : g ≫ s = s)
variable (hfg : f ≫ g = 𝟙 X) (hgf : g ≫ f = 𝟙 X)

def twist (a : X ⟶ X) (ha : a ≫ s = s) : pullback s s ⟶ pullback s s :=
  pullback.lift (pullback.fst s s ≫ a) (pullback.snd s s) (by
    rw [Category.assoc,ha,pullback.condition])

@[simp, reassoc] theorem left_twist (a : X ⟶ X) (ha : a ≫ s = s) :
    twist s a ha ≫ pullback.fst s s = pullback.fst s s ≫ a :=
  pullback.lift_fst _ _ _

@[simp, reassoc] theorem right_twist (a : X ⟶ X) (ha : a ≫ s = s) :
    twist s a ha ≫ pullback.snd s s = pullback.snd s s :=
  pullback.lift_snd _ _ _

/-- The embedding-preserving twist of the genuine original self-product. -/
def inverseTwistIso : pullback s s ≅ pullback s s where
  hom := twist s g hg
  inv := twist s f hf
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,left_twist,← Category.assoc,left_twist,Category.assoc,hgf]
      simp
    · simp
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,left_twist,← Category.assoc,left_twist,Category.assoc,hfg]
      simp
    · simp

include hfg in
lemma g_f_point (x : X) : g (f x) = x := by
  have h := congrArg (fun k : X ⟶ X => k x) hfg
  rw [Scheme.Hom.comp_apply] at h
  exact h.trans rfl

include hgf in
lemma f_g_point (x : X) : f (g x) = x := by
  have h := congrArg (fun k : X ⟶ X => k x) hgf
  rw [Scheme.Hom.comp_apply] at h
  exact h.trans rfl

/-- Given the genuinely embedded finite-left carrier, the actual twist
remains a closed immersion and its right projection is the same map. -/
theorem reindexed_closed (i : T ⟶ pullback s s) [IsClosedImmersion i] :
    IsClosedImmersion (i ≫ (inverseTwistIso s f g hf hg hfg hgf).hom) := by
  infer_instance

theorem reindexed_right (i : T ⟶ pullback s s) :
    (i ≫ (inverseTwistIso s f g hf hg hfg hgf).hom) ≫ pullback.snd s s =
      i ≫ pullback.snd s s := by
  change (i ≫ twist s g hg) ≫ pullback.snd s s = _
  simp

theorem reindexed_left (i : T ⟶ pullback s s) :
    (i ≫ (inverseTwistIso s f g hf hg hfg hgf).hom) ≫ pullback.fst s s =
      (i ≫ pullback.fst s s) ≫ g := by
  change (i ≫ twist s g hg) ≫ pullback.fst s s = _
  rw [Category.assoc,left_twist,← Category.assoc]

/-- Every set-theoretic left fiber is exactly the former fiber at the
actual image point, even for nonclosed generic points. -/
theorem reindexed_fiber (i : T ⟶ pullback s s) (x : X) :
    {z : T | ((i ≫ (inverseTwistIso s f g hf hg hfg hgf).hom) ≫ pullback.fst s s) z = x} =
      {z : T | (i ≫ pullback.fst s s) z = f x} := by
  ext z
  simp only [Set.mem_setOf_eq,reindexed_left,Scheme.Hom.comp_apply]
  constructor
  · intro e
    calc
      pullback.fst s s (i z) =
        f (g (pullback.fst s s (i z))) := (f_g_point f g hgf _).symm
      _ = f x := congrArg (fun a => f a) e
  · intro e
    rw [e,g_f_point f g hfg]

theorem reindexed_fiber_finite (i : T ⟶ pullback s s)
    (finite : ∀ y : X,{z : T | (i ≫ pullback.fst s s) z = y}.Finite) (x : X) :
    {z : T | ((i ≫ (inverseTwistIso s f g hf hg hfg hgf).hom) ≫ pullback.fst s s) z = x}.Finite := by
  rw [reindexed_fiber]
  exact finite (f x)

theorem reindexed_residue_degree (i : T ⟶ pullback s s) (z : T) :
    (((i ≫ (inverseTwistIso s f g hf hg hfg hgf).hom) ≫ pullback.snd s s)).residueDegree z =
        (i ≫ pullback.snd s s).residueDegree z := by
  rw [reindexed_right]

include hfg hgf in
/-- The automorphism's graph left-source reindexing does not change
coheight. The proof is the owner's actual involution proof generalized
to independent inverse maps rather than a self-inverse involution. -/
theorem automorphism_coheight (x : X) : Order.coheight (f x) = Order.coheight x := by
  have fm : Monotone (⇑f : X → X) := f.continuous.specialization_monotone
  have gm : Monotone (⇑g : X → X) := g.continuous.specialization_monotone
  have reflect {a b : X} (e : f a ≤ f b) : a ≤ b := by
    simpa only [g_f_point f g hfg] using gm e
  have fs : StrictMono (⇑f) := by
    intro a b h
    exact lt_of_le_not_ge (fm h.le) (fun e => (not_le_of_gt h) (reflect e))
  refine (Order.coheight_eq_of_strictMono (⇑f) fs ?_ x).symm
  intro a b hab
  refine ⟨g b,?_,f_g_point f g hgf b⟩
  have hlt : f a < f (g b) := by rw [f_g_point f g hgf]; exact hab
  exact lt_of_le_not_ge (reflect hlt.le) (fun h => (not_le_of_gt hlt) (fm h))

include hfg hgf in
/-- The actual automorphism's residue extension is rank one. -/
theorem automorphism_degree_one (x : X) : f.residueDegree x = 1 := by
  haveI : IsIso f := ⟨⟨g,hfg,hgf⟩⟩
  have hsurj : Function.Surjective (f.residueFieldMap x) :=
    (ConcreteCategory.bijective_of_isIso _).2
  letI : Algebra (X.residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  dsimp only [Scheme.Hom.residueDegree]
  refine (finrank_eq_one_iff_of_nonzero' (1 : X.residueField x) one_ne_zero).mpr ?_
  intro w
  obtain ⟨a,ha⟩ := hsurj w
  refine ⟨a,?_⟩
  calc
    a • (1 : X.residueField x) = f.residueFieldMap x a := by
      rw [Algebra.smul_def,mul_one]
      rfl
    _ = w := ha

#print axioms reindexed_closed
#print axioms reindexed_fiber_finite
#print axioms reindexed_residue_degree
#print axioms automorphism_coheight
#print axioms automorphism_degree_one
end GSTNativeGraphPrecomposeGeometry
