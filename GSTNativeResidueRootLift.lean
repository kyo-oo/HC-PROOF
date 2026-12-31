import GSTNativeNilpotentSelector
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Native finite nilpotent correction gives an actual homomorphism from
a polynomial root algebra. A finite separable residue-field presentation
and inverse residual receipt are separate geometric inputs. -/
namespace GSTNativeResidueRootLift
open GSTNativeRationalSelector
variable {K Q T : Type*} [CommRing K] [CommRing Q] [CommRing T]

theorem native_value_eq_eval (f : Polynomial K) (i : K →+* Q) (x : Q) :
    value f.natDegree (fun j => i (f.coeff j)) x = f.eval₂ i x := by
  rw [Polynomial.eval₂_eq_sum_range]
  rfl

theorem native_adjoin_root_lift (f : Polynomial K) (i : K →+* Q)
    (N : Ideal Q) (m : ℕ) (x₀ v : Q) (hn : N^m=⊥)
    (hf : f.eval₂ i x₀ ∈ N)
    (hder : 1-v*difference f.natDegree (fun j => i (f.coeff j)) x₀ x₀ ∈ N) :
    ∃ L : AdjoinRoot f →+* Q, L.comp (AdjoinRoot.of f) = i ∧
      L (AdjoinRoot.root f) - x₀ ∈ N := by
  have hf' : value f.natDegree (fun j => i (f.coeff j)) x₀ ∈ N := by
    rwa [native_value_eq_eval]
  obtain ⟨x,⟨hx,hr⟩,_⟩ := nativeNewton_nilpotent_lift N f.natDegree
    (fun j => i (f.coeff j)) x₀ v m hn hf' hder
  rw [native_value_eq_eval] at hr
  exact ⟨AdjoinRoot.lift i x hr,AdjoinRoot.lift_comp_of hr,by simpa using hx⟩

/-- If the given reduced point map agrees with the base and the lifted
root residue, the resulting actual root-algebra lift is a section of it. -/
theorem native_adjoin_root_lift_over_read (f : Polynomial K) (i : K →+* Q)
    (q : Q →+* T) (target : AdjoinRoot f →+* T)
    (N : Ideal Q) (m : ℕ) (x₀ v : Q)
    (hn : N^m=⊥) (hf : f.eval₂ i x₀ ∈ N)
    (hder : 1-v*difference f.natDegree (fun j => i (f.coeff j)) x₀ x₀ ∈ N)
    (hk : ∀ z ∈ N, q z = 0)
    (hbase : q.comp i = target.comp (AdjoinRoot.of f))
    (hroot : q x₀ = target (AdjoinRoot.root f)) :
    ∃ L : AdjoinRoot f →+* Q, q.comp L = target := by
  obtain ⟨L,hL,hx⟩ := native_adjoin_root_lift f i N m x₀ v hn hf hder
  refine ⟨L,AdjoinRoot.ringHom_ext ?_ ?_⟩
  · rw [RingHom.comp_assoc,hL,hbase]
  · change q (L (AdjoinRoot.root f)) = target (AdjoinRoot.root f)
    have hz := hk _ hx
    rw [map_sub, sub_eq_zero] at hz
    exact hz.trans hroot

end GSTNativeResidueRootLift
