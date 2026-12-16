import GSTTriangularNativeOrbit
import Mathlib.Tactic.Abel
import Mathlib.GroupTheory.CosetCover
import Mathlib.Data.Rat.Denumerable

/-! The owner's all-N adjacent curvature has gap coefficients
`g(k) = channelShift(k+1) - channelShift(k)`.  Use one native fold
and its previous two states to recover each channel, without a
separate spectral projector for every hole.  Channel 0 is the zero
sentinel; real channels start at 1.

The cycle-class square and the curvature equations on the genuine
original-X fiber are the geometric inputs.  No preimage for any
channel except the initial seed is provided. -/

namespace GSTNativeCurvaturePath

variable {A B : Type*} [AddCommGroup A] [Module ℚ A]
  [AddCommGroup B] [Module ℚ B]

/-- GST curvature carry: store the previous and current native cycles. -/
def carry (N : Module.End ℚ A) (g : ℕ → ℚ) (seed : A) : ℕ → A × A
  | 0 => (0, seed)
  | k + 1 =>
    ((carry N g seed k).2,
      (g (k + 1))⁻¹ •
        (N (carry N g seed k).2 + g k • (carry N g seed k).1))

/-- Exact all-N native readout; the next source is explicitly constructed. -/
theorem carry_classes
    (cl : A →ₗ[ℚ] B) (N : Module.End ℚ A) (T : Module.End ℚ B)
    (natural : ∀ z, cl (N z) = T (cl z))
    (g : ℕ → ℚ) (seed : A) (v : ℕ → B) (r : ℕ)
    (hzero : v 0 = 0) (hseed : cl seed = v 1)
    (hgap : ∀ k, k < r → g (k + 1) ≠ 0)
    (hedge : ∀ k, k < r →
      T (v (k + 1)) = g (k + 1) • v (k + 2) - g k • v k) :
    ∀ k, k ≤ r →
      cl (carry N g seed k).1 = v k ∧
      cl (carry N g seed k).2 = v (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨by simpa [carry] using hzero.symm, hseed⟩
  | succ k ih =>
    intro hk
    have hk' : k < r := by omega
    obtain ⟨hp, hc⟩ := ih (by omega)
    constructor
    · exact hc
    · change cl ((g (k + 1))⁻¹ •
        (N (carry N g seed k).2 + g k • (carry N g seed k).1)) = v (k + 2)
      rw [map_smul, map_add, natural, hc, map_smul, hp, hedge k hk',
        sub_add_cancel, smul_smul, inv_mul_cancel₀ (hgap k hk'), one_smul]

/-- All channel classes are produced by the same native fold, not just
asserted to lie in an information-space orbit. -/
theorem source_for_each_channel
    (cl : A →ₗ[ℚ] B) (N : Module.End ℚ A) (T : Module.End ℚ B)
    (natural : ∀ z, cl (N z) = T (cl z))
    (g : ℕ → ℚ) (seed : A) (v : ℕ → B) (r : ℕ)
    (hzero : v 0 = 0) (hseed : cl seed = v 1)
    (hgap : ∀ k, k < r → g (k + 1) ≠ 0)
    (hedge : ∀ k, k < r →
      T (v (k + 1)) = g (k + 1) • v (k + 2) - g k • v k)
    (k : ℕ) (hk : k ≤ r) :
    cl (carry N g seed k).2 = v (k + 1) :=
  (carry_classes cl N T natural g seed v r hzero hseed hgap hedge k hk).2

/-- The very same coefficient equations imply cyclicity of an orbit
started at the first real channel, using the existing GST triangular
elimination.  No full native source frame appears in the premises. -/
theorem curvature_orbit_spans
    (T : Module.End ℚ B) (g : ℕ → ℚ) (v orbit : ℕ → B) (r : ℕ)
    (hzero : v 0 = 0) (hseed : v 1 = orbit 0)
    (horbit : ∀ k, orbit (k + 1) = T (orbit k))
    (hgap : ∀ k, k < r → g (k + 1) ≠ 0)
    (hedge : ∀ k, k < r →
      T (v (k + 1)) = g (k + 1) • v (k + 2) - g k • v k)
    (hcover : GSTTriangularNativeOrbit.channelPrefix (fun k => v (k + 1)) (r + 1) = ⊤) :
    Submodule.span ℚ (Set.range orbit) = ⊤ := by
  apply GSTTriangularNativeOrbit.span_orbit_eq_top T orbit (fun k => v (k + 1))
    (r + 1) horbit hseed _ hcover
  intro k hk
  have hk' : k < r := by omega
  refine ⟨g (k + 1), hgap k hk', ?_⟩
  change T (v (k + 1)) - g (k + 1) • v (k + 2) ∈ _
  rw [hedge k hk']
  have heq : g (k + 1) • v (k + 2) - g k • v k - g (k + 1) • v (k + 2) =
      -(g k • v k) := by abel
  rw [heq]
  apply Submodule.neg_mem
  apply Submodule.smul_mem
  cases k with
  | zero => simpa [hzero] using (GSTTriangularNativeOrbit.channelPrefix (fun k => v (k + 1)) 1).zero_mem
  | succ j =>
    apply Submodule.subset_span
    exact ⟨j, by change j < j + 1 + 1; omega, rfl⟩

#print axioms carry_classes
#print axioms source_for_each_channel
#print axioms curvature_orbit_spans

end GSTNativeCurvaturePath

/-! One-step native folds may be constructed separately in different GST
worlds. Fuse them in the existing rational STRICT word span instead of
composing geometric relations or demanding one letter born with every pivot. -/
namespace GSTNativeCurvaturePath

variable {B : Type*} [AddCommGroup B] [Module ℚ B]

/-- GST simultaneous pivot fusion: all admissible letters respect the ordered
prefix, and each edge admits some letter crossing that prefix. The letters
may vary with the edge. One rational word in their span crosses ALL edges.
The proof uses the same finite hyperplane avoidance as the owner's
`GSTClassicalHodgeCoordinatewiseSeedAssembly`. -/
theorem simultaneous_native_pivots
    (S : Submodule ℚ (Module.End ℚ B)) (v : ℕ → B) (r : ℕ)
    (htri : ∀ T : S, ∀ k : Fin r, ∃ a : ℚ,
      T.1 (v k.val) - a • v (k.val + 1) ∈
        GSTTriangularNativeOrbit.channelPrefix v (k.val + 1))
    (hvisible : ∀ k : Fin r, ∃ T : S,
      T.1 (v k.val) ∉ GSTTriangularNativeOrbit.channelPrefix v (k.val + 1)) :
    ∃ T : S, ∀ k : Fin r, ∃ a : ℚ, a ≠ 0 ∧
      T.1 (v k.val) - a • v (k.val + 1) ∈
        GSTTriangularNativeOrbit.channelPrefix v (k.val + 1) := by
  let read (k : Fin r) : S →ₗ[ℚ] B := {
    toFun := fun T => T.1 (v k.val)
    map_add' := by intro T U; rfl
    map_smul' := by intro q T; rfl }
  let bad (k : Fin r) : Submodule ℚ S :=
    (GSTTriangularNativeOrbit.channelPrefix v (k.val + 1)).comap (read k)
  have hproper : ∀ k, bad k ≠ ⊤ := by
    intro k ht
    obtain ⟨T, hT⟩ := hvisible k
    apply hT
    have hmem : T ∈ bad k := by rw [ht]; trivial
    exact hmem
  have hnotcover : (⋃ k, (bad k : Set S)) ≠ Set.univ := by
    intro hcover
    obtain ⟨k, hk⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcover
    exact hproper k hk
  obtain ⟨T, hT⟩ : ∃ T : S, T ∉ ⋃ k, (bad k : Set S) := by
    by_contra hnone
    apply hnotcover
    ext T
    constructor
    · intro _; trivial
    · intro _
      by_contra hbad
      exact hnone ⟨T, hbad⟩
  refine ⟨T, ?_⟩
  intro k
  obtain ⟨a, ha⟩ := htri T k
  refine ⟨a, ?_, ha⟩
  intro hz
  apply hT
  simp only [Set.mem_iUnion]
  refine ⟨k, ?_⟩
  change T.1 (v k.val) ∈ GSTTriangularNativeOrbit.channelPrefix v (k.val + 1)
  simpa [hz] using ha

#print axioms simultaneous_native_pivots

end GSTNativeCurvaturePath
