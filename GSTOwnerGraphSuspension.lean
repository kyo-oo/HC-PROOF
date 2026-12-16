import GSTOwnerNumericalStage2G
import GSTOwnerExoticObservableSeam

/-!
# The owner signed graph suspension native return

The actual geometric realization takes two projective graphs meeting
along the original X. The edge-chain boundary is a genuine finite
cycle on X. Here we check the exact source algebra, including the
anti-invariant projection and the original degree correction. No
universal higher-chain surjectivity is assumed as an axiom.
-/
noncomputable section
namespace GSTOwnerGraphSuspension

variable {A B X V : Type*}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup V] [Module ℚ V]

/-- An actual signed graph word can be anti-averaged without losing
any of its native seam boundary. -/
def anti (T : B →ₗ[ℚ] B) (b : B) : B := (1/2 : ℚ) • (b - T b)

theorem boundary_anti
    (boundary : B →ₗ[ℚ] A) (T : B →ₗ[ℚ] B)
    (hT : ∀ b, boundary (T b) = -boundary b) (b : B) :
    boundary (anti T b) = boundary b := by
  rw [anti,map_smul,map_sub,hT,sub_neg_eq_add,← two_smul ℚ,smul_smul]
  norm_num

theorem anti_is_odd (T : B →ₗ[ℚ] B) (hT : ∀ b, T (T b) = b) (b : B) :
    T (anti T b) = -anti T b := by
  rw [anti,map_smul,map_sub,hT,← neg_sub,smul_neg]

/-- The actual Betti seam boundary lands exactly in the kernel of
the ambient degree read. This theorem is the direct original-X
return, requiring only a higher native word on that seam. -/
theorem original_source_of_odd_edge_surjective
    (cl : A →ₗ[ℚ] X) (deg : X →ₗ[ℚ] ℚ)
    (boundary : B →ₗ[ℚ] A) (S : B →ₗ[ℚ] V) (bdy : V →ₗ[ℚ] X)
    (hcomm : ∀ b, cl (boundary b) = bdy (S b))
    (hBetti : LinearMap.range bdy = LinearMap.ker deg)
    (T : B →ₗ[ℚ] B)
    (hT : ∀ b, T (T b) = b)
    (hanti : ∀ b, boundary (T b) = -boundary b)
    (L : A) (hd : deg (cl L) ≠ 0)
    (hs : Function.Surjective S) (x : X) :
    ∃ b : B, T b = -b ∧
      cl (boundary b + (deg x / deg (cl L)) • L) = x := by
  classical
  let d := deg x / deg (cl L)
  let y := x - d • cl L
  have hy : y ∈ LinearMap.ker deg := by
    apply LinearMap.mem_ker.mpr
    change deg (x - d • cl L) = 0
    rw [map_sub,map_smul,smul_eq_mul]
    dsimp [d]
    rw [div_mul_cancel₀ _ hd,sub_self]
  rw [← hBetti] at hy
  obtain ⟨v,hv⟩ := hy
  obtain ⟨b,hb⟩ := hs v
  refine ⟨anti T b,anti_is_odd T hT b,?_⟩
  rw [map_add,map_smul,boundary_anti boundary T hanti,hcomm,hb,hv]
  change x - d • cl L + d • cl L = x
  abel

/-- Converse: an actual cycle-class source has a degree-zero chain
lift through the true algebraic edge boundary. If the Betti seam
map is injective, the matching odd source follows. This is the
faithfulness of the weakened graph-suspension target. -/
theorem odd_edge_surjective_of_original_source
    (cl : A →ₗ[ℚ] X) (deg : X →ₗ[ℚ] ℚ)
    (boundary : B →ₗ[ℚ] A) (S : B →ₗ[ℚ] V) (bdy : V →ₗ[ℚ] X)
    (hcomm : ∀ b, cl (boundary b) = bdy (S b))
    (hBetti : LinearMap.range bdy = LinearMap.ker deg)
    (hAlg : LinearMap.range boundary = LinearMap.ker (deg.comp cl))
    (hinj : Function.Injective bdy) (hs : Function.Surjective cl) :
    Function.Surjective S := by
  intro v
  obtain ⟨a,ha⟩ := hs (bdy v)
  have hv : bdy v ∈ LinearMap.ker deg := by
    rw [← hBetti]
    exact ⟨v,rfl⟩
  have ha' : a ∈ LinearMap.ker (deg.comp cl) := by
    exact LinearMap.mem_ker.mpr (by
      change deg (cl a)=0
      rw [ha]
      exact LinearMap.mem_ker.mp hv)
  rw [← hAlg] at ha'
  obtain ⟨b,hb⟩ := ha'
  refine ⟨b,hinj ?_⟩
  rw [← hcomm,hb,ha]

/-- The faithful weakened original-source target. The odd edge
surjectivity and original source surjectivity are exactly
equivalent with the actual degree and boundary complexes. -/
theorem odd_edge_iff_original_source
    (cl : A →ₗ[ℚ] X) (deg : X →ₗ[ℚ] ℚ)
    (boundary : B →ₗ[ℚ] A) (S : B →ₗ[ℚ] V) (bdy : V →ₗ[ℚ] X)
    (hcomm : ∀ b, cl (boundary b) = bdy (S b))
    (hBetti : LinearMap.range bdy = LinearMap.ker deg)
    (hAlg : LinearMap.range boundary = LinearMap.ker (deg.comp cl))
    (hinj : Function.Injective bdy)
    (T : B →ₗ[ℚ] B) (hT : ∀ b, T (T b) = b)
    (hanti : ∀ b, boundary (T b) = -boundary b)
    (L : A) (hd : deg (cl L) ≠ 0) :
    Function.Surjective S ↔ Function.Surjective cl := by
  refine ⟨?_,odd_edge_surjective_of_original_source cl deg boundary S bdy
    hcomm hBetti hAlg hinj⟩
  intro hs x
  obtain ⟨b,_,hb⟩ := original_source_of_odd_edge_surjective cl deg boundary S bdy
    hcomm hBetti T hT hanti L hd hs x
  exact ⟨_,hb⟩

section Chart
open GSTProjectiveOverC GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F GSTGeometricRealizationStage2G
open GSTOwnerNumericalStage2G

/-- The same genuine original-X chart, using its actual codimension
cycle type. The graph seam contributes a native boundary, and
the degree line is represented by an actual original cycle. -/
theorem chart_of_odd_edge
    {Y : SmoothProjectiveComplexScheme} (H : HodgeBigradedBettiData Y) (p : ℕ)
    (hclass : ∀ a, H.cycleClass p a ∈ Fiber H p)
    (deg : Fiber H p →ₗ[ℚ] ℚ)
    (boundary : B →ₗ[ℚ] codimensionCycles Y.X p)
    (S : B →ₗ[ℚ] V) (bdy : V →ₗ[ℚ] Fiber H p)
    (hcomm : ∀ b, nativeClass H p hclass (boundary b) = bdy (S b))
    (hBetti : LinearMap.range bdy = LinearMap.ker deg)
    (T : B →ₗ[ℚ] B) (hT : ∀ b, T (T b) = b)
    (hanti : ∀ b, boundary (T b) = -boundary b)
    (L : codimensionCycles Y.X p) (hd : deg (nativeClass H p hclass L) ≠ 0)
    (hs : Function.Surjective S) :
    Fiber H p ≤ LinearMap.range (H.cycleClass p) := by
  intro x hx
  obtain ⟨b,_,hb⟩ := original_source_of_odd_edge_surjective
    (nativeClass H p hclass) deg boundary S bdy hcomm hBetti T hT hanti L hd hs ⟨x,hx⟩
  exact ⟨_,congrArg Subtype.val hb⟩
end Chart

#print axioms boundary_anti
#print axioms anti_is_odd
#print axioms original_source_of_odd_edge_surjective
#print axioms odd_edge_surjective_of_original_source
#print axioms odd_edge_iff_original_source
#print axioms chart_of_odd_edge
end GSTOwnerGraphSuspension
