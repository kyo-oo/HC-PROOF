import GSTNativeCodimensionCyclePresentation
/-! Exact finite native prime-label gluing. A scheme open meets the closure
of a generic point precisely when it contains that point. The packet
lemma glues coefficients on the ORIGINAL scheme. It does not pay a
global class or physical defect invisible to open restrictions.
Research draft, uncompiled. -/
noncomputable section
open scoped Classical
open AlgebraicGeometry GSTGeometricRealizationStage2D
open GSTNativeCodimensionCyclePresentation
namespace GSTNativePacketGlue

theorem generic_hit_iff {T : Type*} [TopologicalSpace T]
    (x : T) (U : Set T) (hU : IsOpen U) :
    (closure ({x} : Set T) ∩ U).Nonempty ↔ x ∈ U := by
  constructor
  · rintro ⟨y, hyc, hyu⟩
    by_contra hx
    have hs : ({x} : Set T) ⊆ Uᶜ := by
      intro t ht
      have he : t = x := Set.mem_singleton_iff.mp ht
      subst t
      exact hx
    have hy : y ∈ Uᶜ := closure_minimal hs hU.isClosed_compl hyc
    exact hy hyu
  · intro hx
    exact ⟨x, subset_closure (by simp), hx⟩

abbrev Packet (X : Scheme) (p : ℕ) := FiniteCodimensionPresentation X p

def cut {X : Scheme} {p : ℕ} (U : Set X) (z : Packet X p) : Packet X p := by
  classical
  refine Finsupp.onFinset z.support (fun x => if x.1 ∈ U then z x else 0) ?_
  intro x h
  by_cases hx : x.1 ∈ U
  · exact Finsupp.mem_support_iff.mpr (by simpa [hx] using h)
  · simp [hx] at h

@[simp] theorem cut_apply {X : Scheme} {p : ℕ} (U : Set X)
    (z : Packet X p) (x : CodimensionPoint X p) :
    cut U z x = (if x.1 ∈ U then z x else 0) := by
  classical
  simp [cut]

theorem finite_glue {X : Scheme} {p : ℕ} {I : Type*} [Fintype I]
    (U : I → Set X) (z : I → Packet X p)
    (cover : ∀ x : CodimensionPoint X p, ∃ i, x.1 ∈ U i)
    (hlocal : ∀ i, cut (U i) (z i) = z i)
    (hpair : ∀ i j, cut (U i ∩ U j) (z i) = cut (U i ∩ U j) (z j)) :
    ∃! w : Packet X p, ∀ i, cut (U i) w = z i := by
  classical
  let c : CodimensionPoint X p → I := fun x => Classical.choose (cover x)
  have hc (x : CodimensionPoint X p) : x.1 ∈ U (c x) := Classical.choose_spec (cover x)
  let S : Finset (CodimensionPoint X p) := Finset.univ.biUnion (fun i => (z i).support)
  have hs : ∀ x, z (c x) x ≠ 0 → x ∈ S := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨c x, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hx⟩
  let w : Packet X p := Finsupp.onFinset S (fun x => z (c x) x) hs
  have hw : ∀ i, cut (U i) w = z i := by
    intro i
    ext x
    by_cases hx : x.1 ∈ U i
    · have h := congrArg (fun f : Packet X p => f x) (hpair (c x) i)
      have h' : z (c x) x = z i x := by
        simpa [Set.mem_inter_iff, hc x, hx] using h
      simpa [hx,w] using h'
    · have h := congrArg (fun f : Packet X p => f x) (hlocal i)
      simpa [hx] using h
  refine ⟨w, hw, ?_⟩
  intro v hv
  ext x
  have h := congrArg (fun f : Packet X p => f x) (hv (c x))
  have h' := congrArg (fun f : Packet X p => f x) (hw (c x))
  simpa [hc x] using h.trans h'.symm
end GSTNativePacketGlue
