import GSTOwnerGraphSuspension

/-!
# Recursive affine graph waves

In the actual affine double-graph construction the ambient Chow
groups in the needed degrees vanish, so both signed edges are
isomorphisms. This checks arbitrary recursive source return,
with the SAME class receipt at every step, and the codimension
guard against an invalid stable-range argument.
-/
noncomputable section
namespace GSTOwnerAffineGraphWave

variable {A X : ℕ → Type*}
  [∀ s, AddCommGroup (A s)] [∀ s, Module ℚ (A s)]
  [∀ s, AddCommGroup (X s)] [∀ s, Module ℚ (X s)]

def descendNative (e : ∀ s, A (s+1) ≃ₗ[ℚ] A s) :
    ∀ s, A s ≃ₗ[ℚ] A 0
  | 0 => LinearEquiv.refl ℚ (A 0)
  | s+1 => (e s).trans (descendNative e s)

def descendBetti (e : ∀ s, X (s+1) ≃ₗ[ℚ] X s) :
    ∀ s, X s ≃ₗ[ℚ] X 0
  | 0 => LinearEquiv.refl ℚ (X 0)
  | s+1 => (e s).trans (descendBetti e s)

/-- Every native boundary of the recursive graph wave returns
the exact original class; no Hodge-to-Chow selector occurs. -/
theorem descend_natural
    (cl : ∀ s, A s →ₗ[ℚ] X s)
    (aEdge : ∀ s, A (s+1) ≃ₗ[ℚ] A s)
    (xEdge : ∀ s, X (s+1) ≃ₗ[ℚ] X s)
    (hnat : ∀ s a, cl s (aEdge s a) = xEdge s (cl (s+1) a)) :
    ∀ s a, cl 0 (descendNative aEdge s a) = descendBetti xEdge s (cl s a) := by
  intro s
  induction s with
  | zero => intro a; rfl
  | succ s ih =>
    intro a
    change cl 0 (descendNative aEdge s (aEdge s a)) =
      descendBetti xEdge s (xEdge s (cl (s+1) a))
    rw [ih,hnat]

/-- An actual source word at any emergent dimension returns to
the original affine chart by the algebraic edge chain. -/
theorem original_source_of_recursive_wave
    (cl : ∀ s, A s →ₗ[ℚ] X s)
    (aEdge : ∀ s, A (s+1) ≃ₗ[ℚ] A s)
    (xEdge : ∀ s, X (s+1) ≃ₗ[ℚ] X s)
    (hnat : ∀ s a, cl s (aEdge s a) = xEdge s (cl (s+1) a))
    (s : ℕ) (h : Function.Surjective (cl s)) :
    Function.Surjective (cl 0) := by
  intro x
  obtain ⟨a,ha⟩ := h ((descendBetti xEdge s).symm x)
  refine ⟨descendNative aEdge s a,?_⟩
  rw [descend_natural cl aEdge xEdge hnat,ha,LinearEquiv.apply_symm_apply]

/-- Faithfulness: all original native cycles have a graph lift
through the actual higher-cycle boundary isomorphisms. -/
theorem recursive_wave_of_original_source
    (cl : ∀ s, A s →ₗ[ℚ] X s)
    (aEdge : ∀ s, A (s+1) ≃ₗ[ℚ] A s)
    (xEdge : ∀ s, X (s+1) ≃ₗ[ℚ] X s)
    (hnat : ∀ s a, cl s (aEdge s a) = xEdge s (cl (s+1) a))
    (s : ℕ) (h : Function.Surjective (cl 0)) :
    Function.Surjective (cl s) := by
  intro x
  obtain ⟨a,ha⟩ := h (descendBetti xEdge s x)
  refine ⟨(descendNative aEdge s).symm a,?_⟩
  apply (descendBetti xEdge s).injective
  rw [← descend_natural cl aEdge xEdge hnat,LinearEquiv.apply_symm_apply,ha]

/-- Actual original native quotient and all iterated receipts
have exactly the same residual module. Infinite native domains
do not affect the comparison. -/
def recursive_defect_equiv
    (cl : ∀ s, A s →ₗ[ℚ] X s)
    (aEdge : ∀ s, A (s+1) ≃ₗ[ℚ] A s)
    (xEdge : ∀ s, X (s+1) ≃ₗ[ℚ] X s)
    (hnat : ∀ s a, cl s (aEdge s a) = xEdge s (cl (s+1) a))
    (s : ℕ) :
    (X s ⧸ LinearMap.range (cl s)) ≃ₗ[ℚ] (X 0 ⧸ LinearMap.range (cl 0)) :=
  Submodule.Quotient.equiv _ _ (descendBetti xEdge s) (by
    ext x
    constructor
    · rintro ⟨y,⟨a,rfl⟩,rfl⟩
      exact ⟨descendNative aEdge s a,descend_natural cl aEdge xEdge hnat s a⟩
    · rintro ⟨a,rfl⟩
      let b := (descendNative aEdge s).symm a
      refine ⟨cl s b,⟨b,rfl⟩,?_⟩
      change descendBetti xEdge s (cl s b) = cl 0 a
      rw [← descend_natural cl aEdge xEdge hnat s b]
      dsimp [b]
      rw [LinearEquiv.apply_symm_apply])

/-- Properly embedding the preceding world increases algebraic
dimension. This bound is independent of irrelevant padding. -/
theorem recursive_dimension_lower (N : ℕ → ℕ) (n : ℕ)
    (hzero : N 0=n) (hstep : ∀ s, N s+1≤N (s+1)) :
    ∀ s, n+s≤N s := by
  intro s
  induction s with
  | zero => simp [hzero]
  | succ s ih => have h := hstep s; omega

/-- Purely numerical stable-range guard for dimension-indexed
higher cycles. It does not assert a general comparison theorem. -/
theorem stable_range_gap (n p s : ℕ) (N : ℕ → ℕ)
    (hp : 0<p) (hpn : p≤n)
    (hzero : N 0=n) (hstep : ∀ s, N s+1≤N (s+1)) :
    let q := n-p
    let j := N s-q
    s<j ∧ j<2*j-s := by
  have hdim := recursive_dimension_lower N n hzero hstep s
  dsimp
  omega

#print axioms descend_natural
#print axioms original_source_of_recursive_wave
#print axioms recursive_wave_of_original_source
#print axioms recursive_defect_equiv
#print axioms recursive_dimension_lower
#print axioms stable_range_gap
end GSTOwnerAffineGraphWave
