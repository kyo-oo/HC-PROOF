import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace GSTNativeAxisLength
open PowerSeries
variable (K : Type*) [Field K]

noncomputable def axisCoeffs (w : ℕ) : PowerSeries K →ₗ[K] (Fin w → K) where
  toFun f i := PowerSeries.coeff i.val f
  map_add' f g := by funext i; exact map_add _ _ _
  map_smul' a f := by funext i; exact map_smul _ _ _

theorem axisCoeffs_surjective (w : ℕ) : Function.Surjective (axisCoeffs K w) := by
  intro a
  refine ⟨PowerSeries.mk (fun n => if h : n < w then a ⟨n,h⟩ else 0), ?_⟩
  funext i
  simp [axisCoeffs, i.isLt]

theorem axisCoeffs_ker (w : ℕ) : LinearMap.ker (axisCoeffs K w) =
    (Ideal.span ({(PowerSeries.X : PowerSeries K)^w} : Set (PowerSeries K))).restrictScalars K := by
  ext f
  change axisCoeffs K w f = 0 ↔ f ∈ Ideal.span ({(PowerSeries.X : PowerSeries K)^w} : Set (PowerSeries K))
  rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  constructor
  · intro hf n hn
    exact congrFun hf ⟨n,hn⟩
  · intro hf
    funext i
    exact hf i.val i.isLt

noncomputable def axisQuotEquiv (w : ℕ) :
    (PowerSeries K ⧸ Ideal.span ({(PowerSeries.X : PowerSeries K)^w} : Set (PowerSeries K))) ≃ₗ[K] (Fin w → K) := by
  let I : Ideal (PowerSeries K) := Ideal.span {(PowerSeries.X : PowerSeries K)^w}
  have e := (axisCoeffs K w).quotKerEquivOfSurjective (axisCoeffs_surjective K w)
  rw [axisCoeffs_ker] at e
  exact (Submodule.Quotient.restrictScalarsEquiv K I).symm.trans e

theorem axisQuot_finrank (w : ℕ) : Module.finrank K
    (PowerSeries K ⧸ Ideal.span ({(PowerSeries.X : PowerSeries K)^w} : Set (PowerSeries K))) = w := by
  rw [(axisQuotEquiv K w).finrank_eq, Module.finrank_pi, Fintype.card_fin]
end GSTNativeAxisLength
