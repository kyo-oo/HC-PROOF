import GSTNativePacketGlue
import GSTNativeJacobianPulse
import Mathlib.RingTheory.Length

/-! Actual finite codimension-cycle coefficients from local chart
multiplicities. Independent generic stalk and finiteness receipts are
required; class detection is not an input to packet creation. -/
noncomputable section
open AlgebraicGeometry GSTGeometricRealizationStage2D
open GSTNativeCodimensionCyclePresentation GSTNativePacketGlue GSTNativeJacobianPulse
open scoped BigOperators
namespace GSTNativeStalkPacket
attribute [local instance] Classical.decEq Classical.propDecidable
variable {X : Scheme} {p : ℕ}

def pointRead (x : CodimensionPoint X p) : codimensionCycles X p →ₗ[ℚ] ℚ where
  toFun Z := (Z.1 : AlgebraicCycle X ℚ) x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pointRead_atom (x y : CodimensionPoint X p) :
    pointRead x (codimensionPointCycle X p y) = if x = y then 1 else 0 := by
  classical
  by_cases h : x = y
  · subst y
    change Function.locallyFinsuppWithin.single x.1 (1 : ℚ) x.1 = (if x = x then 1 else 0)
    simp
  · have hv : x.1 ≠ y.1 := fun e => h (Subtype.ext e)
    change Function.locallyFinsuppWithin.single y.1 (1 : ℚ) x.1 = (if x = y then 1 else 0)
    simp [h,hv,Ne.symm hv]

@[simp] theorem pointRead_realize (x : CodimensionPoint X p)
    (φ : Packet X p) : pointRead x (realizeFiniteCodimensionPresentation X p φ) = φ x := by
  classical
  rw [linearMap_realizeFiniteCodimensionPresentation]
  simp only [pointRead_atom, smul_eq_mul, Finsupp.sum]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y hy hne
    simp [Ne.symm hne]
  · intro hx
    have hz : φ x = 0 := by
      by_contra hn
      exact hx (Finsupp.mem_support_iff.mpr hn)
    simp [hz]

def chartLengthPacket (U : Set X) (m : CodimensionPoint X p → ℕ)
    (S : Finset (CodimensionPoint X p))
    (hs : ∀ x, x.1 ∈ U → m x ≠ 0 → x ∈ S) : Packet X p := by
  classical
  refine Finsupp.onFinset S (fun x => if x.1 ∈ U then (m x : ℚ) else 0) ?_
  intro x hx
  by_cases ho : x.1 ∈ U
  · apply hs x ho
    intro hz
    exact hx (by simp [ho,hz])
  · exact False.elim (hx (by simp [ho]))

@[simp] theorem chartLengthPacket_apply (U : Set X) (m : CodimensionPoint X p → ℕ)
    (S : Finset (CodimensionPoint X p))
    (hs : ∀ x, x.1 ∈ U → m x ≠ 0 → x ∈ S) (x : CodimensionPoint X p) :
    chartLengthPacket U m S hs x = if x.1 ∈ U then (m x : ℚ) else 0 := by
  classical
  simp [chartLengthPacket]

theorem finite_multiplicity_glue {I : Type*} [Fintype I]
    (U : I → Set X) (m : I → CodimensionPoint X p → ℕ)
    (S : I → Finset (CodimensionPoint X p))
    (hs : ∀ i x, x.1 ∈ U i → m i x ≠ 0 → x ∈ S i)
    (cover : ∀ x : CodimensionPoint X p, ∃ i, x.1 ∈ U i)
    (hm : ∀ i j x, x.1 ∈ U i → x.1 ∈ U j → m i x = m j x) :
    ∃! w : Packet X p, ∀ i x, x.1 ∈ U i →
      pointRead x (realizeFiniteCodimensionPresentation X p w) = (m i x : ℚ) := by
  classical
  let z : I → Packet X p := fun i => chartLengthPacket (U i) (m i) (S i) (hs i)
  have hlocal : ∀ i, cut (U i) (z i) = z i := by
    intro i
    ext x
    by_cases ho : x.1 ∈ U i <;> simp [z,ho]
  have hpair : ∀ i j, cut (U i ∩ U j) (z i) = cut (U i ∩ U j) (z j) := by
    intro i j
    ext x
    by_cases hi : x.1 ∈ U i <;> by_cases hj : x.1 ∈ U j
    · simp [z,Set.mem_inter_iff,hi,hj,hm i j x hi hj]
    · simp [z,Set.mem_inter_iff,hi,hj]
    · simp [z,Set.mem_inter_iff,hi,hj]
    · simp [z,Set.mem_inter_iff,hi,hj]
  obtain ⟨w,hw,_⟩ := finite_glue U z cover hlocal hpair
  have hco : ∀ i x, x.1 ∈ U i → w x = (m i x : ℚ) := by
    intro i x hx
    have h := congrArg (fun f : Packet X p => f x) (hw i)
    simpa [z,hx] using h
  refine ⟨w, ?_, ?_⟩
  · intro i x hx
    simpa only [pointRead_realize] using hco i x hx
  · intro v hv
    ext x
    obtain ⟨i,hi⟩ := cover x
    have h := hv i x hi
    rw [pointRead_realize] at h
    exact h.trans (hco i x hi).symm

/-- True local module lengths, not the base-complex finrank, are glued
once genuine local ring, finite-length and actual chart receipts hold. -/
theorem actual_jacobian_length_glue {I L : Type*} [Fintype I]
    {A : CodimensionPoint X p → Type*}
    [∀ x, CommRing (A x)]
    (U : I → Set X) (f : I → (x : CodimensionPoint X p) → A x)
    (g : I → (x : CodimensionPoint X p) → L → A x)
    (S : I → Finset (CodimensionPoint X p))
    (hfinite : ∀ i x, x.1 ∈ U i → Module.length (A x) (A x ⧸ jacIdeal (f i x) (g i x)) ≠ ⊤)
    (hs : ∀ i x, x.1 ∈ U i →
        (Module.length (A x) (A x ⧸ jacIdeal (f i x) (g i x))).toNat ≠ 0 → x ∈ S i)
    (cover : ∀ x : CodimensionPoint X p, ∃ i, x.1 ∈ U i)
    (transition : ∀ i j x, x.1 ∈ U i → x.1 ∈ U j →
      ∃ (u v : A x) (a : L → A x), u*v=1 ∧ f j x=u*f i x ∧
      ∀ l, g j x l=u*g i x l+a l*f i x) :
    ∃! w : Packet X p, ∀ i x, x.1 ∈ U i →
      pointRead x (realizeFiniteCodimensionPresentation X p w) =
        (((Module.length (A x) (A x ⧸ jacIdeal (f i x) (g i x))).toNat : ℕ) : ℚ) := by
  apply finite_multiplicity_glue U
    (fun i x => (Module.length (A x) (A x ⧸ jacIdeal (f i x) (g i x))).toNat) S hs cover
  intro i j x hi hj
  obtain ⟨u,v,a,hu,hf,hg⟩ := transition i j x hi hj
  have he : g j x = fun l => u*g i x l+a l*f i x := funext hg
  rw [hf,he,unit_jacIdeal _ u v _ a hu]
end GSTNativeStalkPacket
