import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

/-! # Native two-section collision length

Two genuine affine graph sections can meet. Their scheme-theoretic union
is NOT in general the flat two-sheet graph word: its actual graph algebra
is R ⊕ I, where I records all coordinate differences. The residue-field
fiber has dimension 1 + the actual residual ideal rank, which need not
equal two. This computes the native geometry without a cycle-class
naturality assumption. -/
noncomputable section
namespace GSTNativeGraphCollisionLength
open MvPolynomial TensorProduct

variable {R ι : Type*} [CommRing R]

/-- Ideal of genuine coordinate differences. -/
def differenceIdeal (a b : ι → R) : Ideal R :=
  Ideal.span (Set.range fun i => b i - a i)

/-- The actual simultaneous coordinate evaluation on the two graphs. -/
def pairEval (a b : ι → R) : MvPolynomial ι R →ₐ[R] R × R :=
  (MvPolynomial.aeval a).prod (MvPolynomial.aeval b)

theorem graphUnion_ideal (a b : ι → R) :
    RingHom.ker (pairEval a b).toRingHom =
      RingHom.ker (MvPolynomial.aeval a).toRingHom ⊓
      RingHom.ker (MvPolynomial.aeval b).toRingHom := by
  ext p
  change ((MvPolynomial.aeval a p, MvPolynomial.aeval b p) : R × R) = 0 ↔
    MvPolynomial.aeval a p = 0 ∧ MvPolynomial.aeval b p = 0
  simp [Prod.ext_iff]

theorem eval_difference_mem (a b : ι → R) (p : MvPolynomial ι R) :
    MvPolynomial.aeval b p - MvPolynomial.aeval a p ∈ differenceIdeal a b := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
      rw [map_add, map_add]
      have h := (differenceIdeal a b).add_mem hp hq
      convert h using 1 <;> ring
  | mul_X p i hp =>
      rw [map_mul, map_mul, aeval_X, aeval_X]
      have hi : b i - a i ∈ differenceIdeal a b := Ideal.subset_span ⟨i,rfl⟩
      have h := (differenceIdeal a b).add_mem
        ((differenceIdeal a b).mul_mem_left (b i) hp)
        ((differenceIdeal a b).mul_mem_left (MvPolynomial.aeval a p) hi)
      convert h using 1 <;> ring

/-- Both graph values can be prescribed with first read zero and second
read any actual element of the coordinate-difference ideal. -/
theorem realize_ideal_difference (a b : ι → R) {d : R}
    (hd : d ∈ differenceIdeal a b) :
    ∃ p : MvPolynomial ι R, MvPolynomial.aeval a p = 0 ∧ MvPolynomial.aeval b p = d := by
  unfold differenceIdeal at hd
  induction hd using Submodule.span_induction with
  | mem d hd =>
      obtain ⟨i,rfl⟩ := hd
      exact ⟨X i - C (a i),by simp,by simp⟩
  | zero => exact ⟨0,by simp,by simp⟩
  | add x y hx hy ihx ihy =>
      obtain ⟨p,hpa,hpb⟩ := ihx
      obtain ⟨q,hqa,hqb⟩ := ihy
      exact ⟨p+q,by rw [map_add,hpa,hqa,add_zero],by rw [map_add,hpb,hqb]⟩
  | smul r x hx ih =>
      obtain ⟨p,hpa,hpb⟩ := ih
      refine ⟨C r * p,by rw [map_mul,aeval_C,hpa,mul_zero],?_⟩
      rw [map_mul,aeval_C,hpb,smul_eq_mul]
      rfl

/-- Exact image condition of the simultaneous graph evaluation. -/
theorem pair_image_iff (a b : ι → R) (x y : R) :
    (x,y) ∈ LinearMap.range (pairEval a b).toLinearMap ↔
      y-x ∈ differenceIdeal a b := by
  constructor
  · rintro ⟨p,hp⟩
    have he : (MvPolynomial.aeval a p,MvPolynomial.aeval b p) = (x,y) := hp
    have ha : MvPolynomial.aeval a p = x := congrArg Prod.fst he
    have hb : MvPolynomial.aeval b p = y := congrArg Prod.snd he
    rw [← ha,← hb]
    exact eval_difference_mem a b p
  · intro h
    obtain ⟨p,ha,hb⟩ := realize_ideal_difference a b h
    refine ⟨C x+p,?_⟩
    change (MvPolynomial.aeval a (C x+p),MvPolynomial.aeval b (C x+p)) = (x,y)
    rw [map_add, map_add,aeval_C,aeval_C,ha,hb,add_zero]
    change (x,x+(y-x)) = (x,y)
    congr 1
    ring

/-- Actual graph-union quotient ring by simultaneous graph evaluation.
Its defining ideal is literally the intersection of the two graph
kernels by graphUnion_ideal. -/
abbrev GraphUnion (a b : ι → R) :=
  (MvPolynomial ι R) ⧸ RingHom.ker (pairEval a b).toRingHom

/-- The graph union's actual image is R ⊕ I as an R-module, with I the
coordinate-difference ideal. -/
def imageEquiv (a b : ι → R) :
    LinearMap.range (pairEval a b).toLinearMap ≃ₗ[R] R × differenceIdeal a b where
  toFun p := (p.1.1,⟨p.1.2-p.1.1,(pair_image_iff a b _ _).mp p.2⟩)
  invFun p := ⟨(p.1,p.1+p.2.1),(pair_image_iff a b _ _).mpr (by simpa using p.2.2)⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl (by simp)
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simp
  map_add' p q := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (p.1.2+q.1.2)-(p.1.1+q.1.1) = (p.1.2-p.1.1)+(q.1.2-q.1.1)
      ring
  map_smul' r p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change r*p.1.2-r*p.1.1 = r*(p.1.2-p.1.1)
      ring

/-- Quotient by the literal two-graph union ideal, using its native
simultaneous evaluation quotient presentation. -/
def graphUnionEquiv (a b : ι → R) :
    GraphUnion a b ≃ₗ[R] R × differenceIdeal a b :=
  (Ideal.quotientKerEquivRange (pairEval a b)).toLinearEquiv.trans (imageEquiv a b)

/-- Actual base change of the graph union to a field, including the
coordinate-difference module in the genuine fiber. -/
def collisionFiberEquiv (a b : ι → R) (K : Type*) [Field K] [Algebra R K] :
    (K ⊗[R] GraphUnion a b) ≃ₗ[K] K × (K ⊗[R] differenceIdeal a b) :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) (graphUnionEquiv a b)).trans
    ((TensorProduct.prodRight R K K R (differenceIdeal a b)).trans
      ((TensorProduct.AlgebraTensorModule.rid R K K).prodCongr
        (LinearEquiv.refl K (K ⊗[R] differenceIdeal a b))))

theorem collisionFiber_finrank (a b : ι → R) (K : Type*) [Field K] [Algebra R K]
    [Module.Finite K (K ⊗[R] differenceIdeal a b)] :
    Module.finrank K (K ⊗[R] GraphUnion a b) =
      1 + Module.finrank K (K ⊗[R] differenceIdeal a b) := by
  rw [(collisionFiberEquiv a b K).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- The residual module in the fiber is exactly I / mI over the base.
Thus no flatness or rank-one claim for I is implicit in the collision
formula. -/
def collisionResidualQuotient (a b : ι → R) (m : Ideal R) :
    ((R ⧸ m) ⊗[R] differenceIdeal a b) ≃ₗ[R]
      (differenceIdeal a b) ⧸ (m • (⊤ : Submodule R (differenceIdeal a b))) :=
  TensorProduct.quotTensorEquivQuotSMul (differenceIdeal a b) m

/-- Any collision with residual ideal rank greater than one fails the
putative flat two-sheet fiber length. This is an actual module-length
defect, not a coordinate-only counterexample. -/
theorem collision_not_two (a b : ι → R) (K : Type*) [Field K] [Algebra R K]
    [Module.Finite K (K ⊗[R] differenceIdeal a b)]
    (h : Module.finrank K (K ⊗[R] differenceIdeal a b) > 1) :
    Module.finrank K (K ⊗[R] GraphUnion a b) ≠ 2 := by
  rw [collisionFiber_finrank a b K]
  exact ne_of_gt (Nat.add_lt_add_left h 1)

/-! The actual two-coordinate collision is a union of the zero section
and the identity graph, on the affine chart of projective space. The
origin ideal is generated by the coordinate variables; its genuine
residual module has dimension the number of coordinates. -/
section OriginCollision
variable (K ι : Type*) [Field K] [Fintype ι] [DecidableEq ι]
local notation "B" => MvPolynomial ι K
local notation "I" => differenceIdeal (fun _ : ι => (0 : B)) (fun i => X i)
local instance : Algebra B K :=
  (MvPolynomial.aeval (fun _ : ι => (0 : K))).toRingHom.toAlgebra

def originGen (i : ι) : I :=
  ⟨X i, by
    apply Ideal.subset_span
    exact ⟨i, by simp⟩⟩

theorem originGenSpan : Submodule.span B (Set.range (originGen K ι)) = ⊤ := by
  apply (Submodule.span_range_subtype_eq_top_iff I (fun i => (originGen K ι i).2)).mpr
  change Submodule.span B (Set.range fun i : ι => (X i : B)) = I
  unfold differenceIdeal
  simp

theorem evalZero_on_originIdeal (x : I) :
    MvPolynomial.aeval (fun _ : ι => (0 : K)) (x : B) = 0 := by
  have hs : I ≤ RingHom.ker (MvPolynomial.aeval (fun _ : ι => (0 : K))).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    simp [RingHom.mem_ker]
  exact hs x.2

/-- Genuine first derivative at the common zero of both sections. On
the difference ideal the Leibniz law is R-linear over residue evaluation. -/
def originDerivative (i : ι) : I →ₗ[B] K where
  toFun x := MvPolynomial.aeval (fun _ : ι => (0 : K)) (pderiv i (x : B))
  map_add' x y := by
    change MvPolynomial.aeval (fun _ : ι => (0 : K)) (pderiv i ((x : B)+(y : B))) = _
    simp
  map_smul' r x := by
    change MvPolynomial.aeval (fun _ : ι => (0 : K)) (pderiv i (r*(x : B))) =
      MvPolynomial.aeval (fun _ : ι => (0 : K)) r *
        MvPolynomial.aeval (fun _ : ι => (0 : K)) (pderiv i (x : B))
    rw [pderiv_mul,map_add,map_mul,map_mul,evalZero_on_originIdeal K ι x]
    simp

def originTensorGen (i : ι) : K ⊗[B] I := 1 ⊗ₜ[B] originGen K ι i

def originTensorRead : (K ⊗[B] I) →ₗ[K] (ι → K) :=
  LinearMap.pi (fun i => (originDerivative K ι i).liftBaseChange K)

theorem originTensorRead_gen (i : ι) :
    originTensorRead K ι (originTensorGen K ι i) = Pi.single i 1 := by
  funext j
  change (originDerivative K ι j).liftBaseChange K
      (1 ⊗ₜ[B] originGen K ι i) = (Pi.single i (1 : K) : ι → K) j
  rw [LinearMap.liftBaseChange_one_tmul]
  change MvPolynomial.aeval (fun _ : ι => (0 : K)) (pderiv j (X i : B)) = (Pi.single i (1 : K) : ι → K) j
  by_cases h : j=i
  · subst j
    simp
  · rw [pderiv_X_of_ne (Ne.symm h)]
    simp [Pi.single_apply,h]

theorem originTensorSpan :
    Submodule.span K (Set.range (originTensorGen K ι)) = ⊤ := by
  have h := congrArg (fun U : Submodule B I => U.baseChange K) (originGenSpan K ι)
  rw [Submodule.baseChange_span,Submodule.baseChange_top] at h
  rw [← Set.range_comp] at h
  exact h

theorem originResidualRank : Module.finrank K (K ⊗[B] I) = Fintype.card ι := by
  have hi : LinearIndependent K (originTensorGen K ι) := by
    apply LinearIndependent.of_comp (originTensorRead K ι)
    have he : (originTensorRead K ι) ∘ (originTensorGen K ι) = Pi.basisFun K ι := by
      funext i
      rw [Function.comp_apply, originTensorRead_gen, Pi.basisFun_apply]
    rw [he]
    exact (Pi.basisFun K ι).linearIndependent
  have h := finrank_span_eq_card hi
  rw [originTensorSpan K ι,finrank_top] at h
  exact h

instance originIdealFinite : Module.Finite B I := by
  classical
  refine ⟨⟨Finset.univ.image (originGen K ι),?_⟩⟩
  simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using originGenSpan K ι

/-- The global identity and constant-origin graph components share a
closed support point. The actual union fiber is 1+n dimensional in
an n-coordinate smooth affine chart, not invariably 2. -/
theorem originCollision_finrank :
    Module.finrank K (K ⊗[B] GraphUnion (fun _ : ι => (0 : B)) (fun i => X i)) =
      1 + Fintype.card ι := by
  rw [collisionFiber_finrank,originResidualRank]

theorem twoCoordinateCollision_rank_three :
    letI : Algebra (MvPolynomial (Fin 2) K) K :=
      (MvPolynomial.aeval (fun _ : Fin 2 => (0 : K))).toRingHom.toAlgebra
    Module.finrank K (K ⊗[MvPolynomial (Fin 2) K]
      GraphUnion (fun _ : Fin 2 => (0 : MvPolynomial (Fin 2) K)) (fun i => X i)) = 3 := by
  letI : Algebra (MvPolynomial (Fin 2) K) K :=
    (MvPolynomial.aeval (fun _ : Fin 2 => (0 : K))).toRingHom.toAlgebra
  simpa using originCollision_finrank K (Fin 2)

end OriginCollision

#print axioms originCollision_finrank
#print axioms twoCoordinateCollision_rank_three
#print axioms graphUnion_ideal
#print axioms pair_image_iff
#print axioms graphUnionEquiv
#print axioms collisionFiber_finrank
#print axioms collisionResidualQuotient
#print axioms collision_not_two
end GSTNativeGraphCollisionLength
