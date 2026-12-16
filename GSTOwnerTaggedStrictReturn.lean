import GSTOwnerNonabelianReserve

/-!
# GST strict tagged fiber return

The geometric argument constructs a single left-finite carrier using
the finite torsor multiplicity levels and a genuine invariant elliptic
readout. This module checks the exact finite weight accounting and
the compression of a full native operator span to a split invariant
fiber. Scheme images, finite étale pull/push and the algebraic
translation action are separately established in the derivation.
-/

noncomputable section
open scoped BigOperators
namespace GSTOwnerTaggedStrictReturn

section TaggedLevels
variable {I J V : Type*} [Fintype I] [DecidableEq I]
  [AddCommMonoid V]

/-- One actual reduced point is returned once for each active
weight level; distinct geometric tags make these disjoint. -/
theorem sum_weight_levels (w : I → ℕ) (v : I → V) (N : ℕ)
    (hw : ∀ i, w i≤N) :
    (∑ j ∈ Finset.range N, ∑ i : I, if j<w i then v i else 0) =
      ∑ i : I, w i • v i := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter]
  have heq : (Finset.range N).filter (fun j => j<w i)=Finset.range (w i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h (hw i),h⟩⟩
  rw [heq, Finset.sum_const, Finset.card_range]

/-- Distinct readout values separate every pair of points from
different level carriers, even on an exceptional left fiber.
There is no requirement that the original right point is distinct. -/
theorem marked_levels_disjoint (read : J → V) (move : ℕ → J → J)
    (base : V) (tag : ℕ → V)
    (hmove : ∀ j x, read x=base → read (move j x)=tag j)
    (htag : Function.Injective tag) (j k : ℕ) (x y : J)
    (hx : read x=base) (hy : read y=base) (hne : j≠k) :
    move j x≠move k y := by
  intro h
  apply hne
  apply htag
  calc
    tag j = read (move j x) := (hmove j x hx).symm
    _ = read (move k y) := congrArg read h
    _ = tag k := hmove k y hy

end TaggedLevels

section SignedCM
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- The owner's signed-wave decomposition separates PLUS and MINUS
CM navigation using only four genuine signed assignments. The mixed
quadratic term cancels without requiring independent CM embeddings
on an actual integral isogeny. -/
def signedShear (c P Q R : V) (a b : K) : V :=
  c+a • P+b • Q+(a*b) • R

theorem signedShear_plus (c P Q R : V) (a b : K) (hab : a≠b) :
    (2*(a-b))⁻¹ •
      ((signedShear c P Q R a b-signedShear c P Q R (-a) (-b)) -
        b • (signedShear (K := K) c P Q R 1 1-signedShear (K := K) c P Q R (-1) (-1)))=P := by
  have h :
      (signedShear c P Q R a b-signedShear c P Q R (-a) (-b)) -
        b • (signedShear (K := K) c P Q R 1 1-signedShear (K := K) c P Q R (-1) (-1)) =
        (2*(a-b)) • P := by
    unfold signedShear
    module
  rw [h,smul_smul,inv_mul_cancel₀ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hab)),one_smul]

theorem signedShear_minus (c P Q R : V) (a b : K) (hab : a≠b) :
    (2*(a-b))⁻¹ •
      (a • (signedShear (K := K) c P Q R 1 1-signedShear (K := K) c P Q R (-1) (-1)) -
        (signedShear c P Q R a b-signedShear c P Q R (-a) (-b)))=Q := by
  have h :
      a • (signedShear (K := K) c P Q R 1 1-signedShear (K := K) c P Q R (-1) (-1)) -
        (signedShear c P Q R a b-signedShear c P Q R (-a) (-b)) =
        (2*(a-b)) • Q := by
    unfold signedShear
    module
  rw [h,smul_smul,inv_mul_cancel₀ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hab)),one_smul]

end SignedCM

section OperatorCompression
variable {K B C I : Type*} [Field K]
  [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

/-- A single full operator space on an auxiliary chart can return to
the invariant fiber by the actual split push/pull maps. -/
def compress (inc : C →ₗ[K] B) (read : B →ₗ[K] C) :
    Module.End K B →ₗ[K] Module.End K C where
  toFun T := read.comp (T.comp inc)
  map_add' T S := by ext x; simp
  map_smul' r T := by ext x; simp

/-- Every operator on the destination has an explicit preimage under
compression, including operators breaking spectral collisions. -/
theorem compress_surjective (inc : C →ₗ[K] B) (read : B →ₗ[K] C)
    (h : ∀ x, read (inc x)=x) : Function.Surjective (compress inc read) := by
  intro S
  refine ⟨inc.comp (S.comp read), ?_⟩
  ext x
  simp [compress, h]

/-- A spanning family of actual cover operators yields a spanning family
of compressed strict operators. No individual cover operator need
commute with the deck action. -/
theorem compressed_span_top (inc : C →ₗ[K] B) (read : B →ₗ[K] C)
    (h : ∀ x, read (inc x)=x) (T : I → Module.End K B)
    (hspan : Submodule.span K (Set.range T)=⊤) :
    Submodule.span K (Set.range (fun i => compress inc read (T i)))=⊤ := by
  have hm : Submodule.map (compress inc read) (Submodule.span K (Set.range T))=⊤ := by
    rw [hspan, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (compress_surjective inc read h)
  rw [Submodule.map_span, ← Set.range_comp] at hm
  exact hm

end OperatorCompression

#print axioms sum_weight_levels
#print axioms marked_levels_disjoint
#print axioms signedShear_plus
#print axioms signedShear_minus
#print axioms compressed_span_top

end GSTOwnerTaggedStrictReturn
