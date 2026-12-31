import GSTNativeForcedTwoTensor
import GSTNativeCyclicPrimitiveGram
import Mathlib.Tactic
noncomputable section
namespace GSTNativeDiagonalTensorContrast
open GSTNativeForcedTwoTensor GSTNativeCyclicPrimitiveGram
open scoped BigOperators

def diagKernel (a : ℚ) (s t : Bool) : ℚ := if s=t then a else 1

theorem diag_tensor_blind (a : ℚ) (ha : a^2≠1) : ∀ (n : ℕ) (c : (Fin n→Bool)→ℚ),
    (∀ s, tensorRead (diagKernel a) c s=0) → c=0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro c h
    funext s
    have hh := h s
    simp [tensorRead] at hh
    exact (congrArg c (Subsingleton.elim s _)).trans hh
  | succ n ih =>
    intro c h
    let c0 := fun t : Fin n→Bool => c (Fin.cons false t)
    let c1 := fun t : Fin n→Bool => c (Fin.cons true t)
    have h0 : ∀ s, tensorRead (diagKernel a) c0 s=0 := by
      intro s
      have hF := h (Fin.cons false s)
      have hT := h (Fin.cons true s)
      rw [tensor_cons] at hF hT
      change a*tensorRead (diagKernel a) c0 s + 1*tensorRead (diagKernel a) c1 s=0 at hF
      change 1*tensorRead (diagKernel a) c0 s + a*tensorRead (diagKernel a) c1 s=0 at hT
      have hh : (a^2-1)*tensorRead (diagKernel a) c0 s=0 := by linear_combination a*hF-hT
      exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr ha)
    have h1 : ∀ s, tensorRead (diagKernel a) c1 s=0 := by
      intro s
      have hh := h (Fin.cons false s)
      rw [tensor_cons] at hh
      change a*tensorRead (diagKernel a) c0 s + 1*tensorRead (diagKernel a) c1 s=0 at hh
      simpa [h0 s] using hh
    have z0 := ih c0 h0
    have z1 := ih c1 h1
    funext s
    obtain ⟨⟨b,t⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1)=>Bool)).surjective s
    cases b
    · exact congrFun z0 t
    · exact congrFun z1 t

/-- Conditional calibrated binary-sheet contrast matrix has no blind
coefficient direction when independent local/excess class receipts give
this exact tensor pairing. -/
theorem binary_sheet_full_rank (a : ℚ) (ha : a^2≠1) (p r : ℕ)
    (c : (Fin p→Bool)→Fin r→ℚ)
    (h : ∀ s j, gramRead (fun k => tensorRead (diagKernel a) (fun t=>c t k) s) j=0) :
    c=0 := by
  have ht (s : Fin p→Bool) : (fun k => tensorRead (diagKernel a) (fun t=>c t k) s)=0 := by
    apply gram_injective
    funext j
    simpa [gramRead] using h s j
  have hc (k : Fin r) : (fun t=>c t k)=0 := diag_tensor_blind a ha p _ (fun s => congrFun (ht s) k)
  funext t k
  exact congrFun (hc k) t
#print axioms diag_tensor_blind
#print axioms binary_sheet_full_rank
end GSTNativeDiagonalTensorContrast
