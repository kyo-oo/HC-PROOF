import GSTNativeCriticalNormalContacts
open scoped BigOperators
open GSTNativeNormalAffineSpan GSTNativeCriticalNormalContacts
noncomputable section
namespace GSTNativeCriticalTinyTranslation
set_option maxHeartbeats 500000
/-- One tiny normal translation excludes ALL rank deficient critical
simplexes and ALL facets of the finite actual bank at once. -/
theorem critical_tiny_translation {I : Type*} [Finite I] {m : ℕ}
    (v : I → Fin (m+2) → Fin (m+1) → ℝ) (ε : ℝ) (hε:0<ε) :
    ∃ t : Fin (m+1)→ℝ, ‖t‖<ε ∧
    (∀ i,normalDirection (v i)≠⊤→∀ w:Fin (m+2)→ℝ, (∑ j,w j=1)→ (∑ j,w j • v i j)+t≠0) ∧
    (∀ i (r:Fin (m+2)) (w:Fin (m+2)→ℝ), (∑ j,w j=1)→w r=0→(∑ j,w j • v i j)+t≠0) := by
  classical
  let J := ({i : I // normalDirection (v i) ≠ ⊤}) ⊕ (I × Fin (m+2))
  let P : J → Submodule ℝ (Fin (m+1)→ℝ) := Sum.elim
    (fun i => normalDirection (v i.1)) (fun ir => normalDirection (fun j : Fin (m+1) => v ir.1 (ir.2.succAbove j)))
  let a : J → Fin (m+1)→ℝ := Sum.elim (fun i => -v i.1 0) (fun ir => -v ir.1 (ir.2.succAbove 0))
  have hp : ∀ j,P j≠⊤ := by
    intro j
    cases j with
    | inl i => exact i.2
    | inr ir =>
      change normalDirection (fun j : Fin (m+1) => v ir.1 (ir.2.succAbove j)) ≠ ⊤
      exact normalDirection_proper _ (Nat.lt_succ_self m)
  obtain ⟨t,ht,htP⟩ := GSTNativeTinyAffineAvoidance.tiny_affine_avoidance P a hp ε hε
  refine ⟨t,ht,?_,?_⟩
  · intro i hi w hw
    have ha := htP (Sum.inl ⟨i,hi⟩)
    change t - (-v i 0) ∉ normalDirection (v i) at ha
    exact contact_excluded (v i) t ha w hw
  · intro i r w hs hz hc
    let wf := fun j : Fin (m+1) => w (r.succAbove j)
    have hsf : ∑ j,wf j=1 := by
      rw [Fin.sum_univ_succAbove _ r,hz,zero_add] at hs
      exact hs
    have hcf : (∑ j,wf j • v i (r.succAbove j))+t=0 := by
      rw [Fin.sum_univ_succAbove _ r,hz,zero_smul,zero_add] at hc
      exact hc
    have ha := htP (Sum.inr (i,r))
    change t - (-v i (r.succAbove 0)) ∉ normalDirection (fun j : Fin (m+1) => v i (r.succAbove j)) at ha
    exact contact_excluded (fun (j : Fin (m+1)) => v i (r.succAbove j)) t ha wf hsf hcf


#print axioms critical_tiny_translation
end GSTNativeCriticalTinyTranslation
