import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic

/-! Actual relative dual flag bases: flags in the closed upper cone which
survive its strict upper boundary are precisely flags beginning at σ.
This is an augmented correspondence, so the singleton goes to the empty flag. -/
namespace GSTNativeActualDualRelativeFlag
open scoped BigOperators
noncomputable section
variable {A : Type*} [Preorder A]

abbrev Cone (σ : A) (r : ℕ) :=
  {f : Fin (r+1) → A // StrictMono f ∧ f 0 = σ}

abbrev Link (σ : A) (r : ℕ) :=
  {f : Fin r → A // StrictMono f ∧ ∀ i, σ < f i}

def tail (σ : A) (r : ℕ) (f : Cone σ r) : Link σ r :=
  ⟨fun i => f.val i.succ, f.property.1.comp Fin.strictMono_succ,
    fun i => by have h := f.property.1 (show (0 : Fin (r+1)) < i.succ by exact Nat.zero_lt_succ _); simpa only [f.property.2] using h⟩

def prepend (σ : A) (r : ℕ) (f : Link σ r) : Cone σ r := by
  refine ⟨Fin.cons σ f.val, ?_, rfl⟩
  exact Fin.strictMono_cons.mpr ⟨f.property.2, f.property.1⟩

def tailEquiv (σ : A) (r : ℕ) : Cone σ r ≃ Link σ r where
  toFun := tail σ r
  invFun := prepend σ r
  left_inv f := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun i => rfl) i
    exact f.property.2.symm
  right_inv f := by
    apply Subtype.ext
    funext i
    rfl

/-- The unique empty upper flag is the tail of the singleton σ. -/
theorem empty_link_unique (σ : A) (f g : Link σ 0) : f = g := by
  apply Subtype.ext
  funext i
  exact Fin.elim0 i

theorem singleton_cone_unique (σ : A) (f g : Cone σ 0) : f = g :=
  (tailEquiv σ 0).injective (empty_link_unique σ _ _)

/-- Removing σ gives a strict upper-boundary flag, hence a zero relative face. -/
theorem first_face_boundary (σ : A) (r : ℕ) (f : Cone σ (r+1)) :
    ∀ i : Fin (r+1), σ < f.val ((0 : Fin (r+2)).succAbove i) := by
  intro i
  exact (tail σ (r+1) f).property.2 i

def linkFace (σ : A) (r : ℕ) (i : Fin (r+1)) (f : Link σ (r+1)) : Link σ r :=
  ⟨fun j => f.val (i.succAbove j),
    f.property.1.comp (Fin.succAboveOrderEmb i).strictMono,
    fun j => f.property.2 _⟩

def coneFace (σ : A) (r : ℕ) (i : Fin (r+1)) (f : Cone σ (r+1)) : Cone σ r :=
  ⟨fun j => f.val (i.succ.succAbove j),
    f.property.1.comp (Fin.succAboveOrderEmb i.succ).strictMono,
    by change f.val (i.succ.succAbove 0) = σ; rw [Fin.succ_succAbove_zero]; exact f.property.2⟩

theorem actual_face_tail (σ : A) (r : ℕ) (i : Fin (r+1)) (f : Cone σ (r+1)) :
    tail σ r (coneFace σ r i f) = linkFace σ r i (tail σ (r+1) f) := by
  apply Subtype.ext
  funext j
  change f.val (i.succ.succAbove j.succ) = f.val ((i.succAbove j).succ)
  rw [Fin.succ_succAbove_succ]

def tailChain (σ : A) (r : ℕ) :
    (Cone σ r →₀ ℚ) →ₗ[ℚ] (Link σ r →₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ (tail σ r)

def coneBoundary (σ : A) (r : ℕ) :
    (Cone σ (r+1) →₀ ℚ) →ₗ[ℚ] (Cone σ r →₀ ℚ) :=
  ∑ i : Fin (r+1), ((-1:ℚ)^(i.val+1)) • Finsupp.lmapDomain ℚ ℚ (coneFace σ r i)

def linkBoundary (σ : A) (r : ℕ) :
    (Link σ (r+1) →₀ ℚ) →ₗ[ℚ] (Link σ r →₀ ℚ) :=
  ∑ i : Fin (r+1), ((-1:ℚ)^i.val) • Finsupp.lmapDomain ℚ ℚ (linkFace σ r i)

/-- Relative boundary transported by deleting its least face is minus the
augmented link boundary, on all actual finite chains, not just dimensions. -/
theorem relative_boundary_shift (σ : A) (r : ℕ) :
    (tailChain σ r).comp (coneBoundary σ r) =
      - (linkBoundary σ r).comp (tailChain σ (r+1)) := by
  ext f q
  simp [tailChain, coneBoundary, linkBoundary, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, actual_face_tail, pow_succ, mul_neg, mul_one,
    Finset.sum_neg_distrib]


section ClosedCone
variable {P : Type*} [PartialOrder P] [DecidableEq P]

abbrev Closed (σ : P) (r : ℕ) :=
  {f : Fin (r+1) → P // StrictMono f ∧ σ ≤ f 0}

/-- Every actual closed-cone flag belongs to exactly one of the retained
first-face basis or the strict upper-boundary basis. -/
def closedBasis (σ : P) (r : ℕ) : Closed σ r ≃ Cone σ r ⊕ Link σ (r+1) where
  toFun f := if h : f.val 0 = σ then Sum.inl ⟨f.val, f.property.1, h⟩
    else Sum.inr ⟨f.val, f.property.1, fun i =>
      lt_of_lt_of_le (lt_of_le_of_ne f.property.2 (Ne.symm h)) (f.property.1.monotone (Fin.zero_le i))⟩
  invFun s := match s with
    | Sum.inl f => ⟨f.val, f.property.1, f.property.2.ge⟩
    | Sum.inr f => ⟨f.val, f.property.1, (f.property.2 0).le⟩
  left_inv f := by
    by_cases h : f.val 0 = σ
    · simp only [dif_pos h]
    · simp only [dif_neg h]
  right_inv s := by
    cases s with
    | inl f => simp only [f.property.2, dite_true]
    | inr f =>
      have h : f.val 0 ≠ σ := ne_of_gt (f.property.2 0)
      simp only [h, dite_false]

/-- Exact splitting of closed-cone chains into the surviving basis and
the strict-boundary basis. This is the direct-sum presentation of the
relative quotient, with no linear independence assumptions on flags. -/
def closedChainSplit (σ : P) (r : ℕ) :
    (Closed σ r →₀ ℚ) ≃ₗ[ℚ] (Cone σ r →₀ ℚ) × (Link σ (r+1) →₀ ℚ) :=
  (Finsupp.domLCongr (R := ℚ) (M := ℚ) (closedBasis σ r)).trans
    (Finsupp.sumFinsuppLEquivProdFinsupp ℚ)

end ClosedCone

/-- Actual finite flag filtration by least-face rank. Every deletion
preserves the decreasing filtration because the new least face is
above the original least face. -/
theorem least_rank_face (rank : A → ℕ) (hr : Monotone rank)
    (r : ℕ) (f : Fin (r+2) → A) (hf : StrictMono f)
    (i : Fin (r+2)) (k : ℕ) (hk : k ≤ rank (f 0)) :
    k ≤ rank (f (i.succAbove 0)) :=
  hk.trans (hr (hf.monotone (Fin.zero_le _)))

/-- For a finite face-poset the decreasing least-face filtration has
an explicit finite terminal level; no finite flag can survive it. -/
theorem finite_filtration_terminal [Fintype A] (rank : A → ℕ)
    (r : ℕ) (f : Fin (r+1) → A) :
    ¬ (Finset.univ.sup rank + 1 ≤ rank (f 0)) := by
  classical
  have h : rank (f 0) ≤ Finset.univ.sup rank :=
    Finset.le_sup (f := rank) (Finset.mem_univ (f 0))
  omega

end
end GSTNativeActualDualRelativeFlag
