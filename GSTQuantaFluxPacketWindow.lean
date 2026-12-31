import GSTQuantaFluxSourceWindow
import GSTNativeBankSearch

/-! Authentic native packet support read enters the actual Astra Quanta
Flux scheduler. The selected letter is a genuine original-X codimension
cycle. A nonzero read of the actual packet must already be established. -/
noncomputable section
open AlgebraicGeometry GSTGeometricRealizationStage2D
open GSTNativeCodimensionCyclePresentation GSTNativePacketGlue GSTNativeBankSearch
namespace GSTSConstructionField.QuantaFlux
open Wave
variable {X : Scheme} {p : ℕ} {J : Type*}

theorem packet_read_has_wave_window
    (r : codimensionCycles X p →ₗ[ℚ] ℚ)
    (D : J → codimensionCycles X p →+ codimensionCycles X p)
    (w : Packet X p) (hit : r (realizeFiniteCodimensionPresentation X p w) ≠ 0)
    (after : ℕ) :
    ∃ x ∈ w.support, ∃ a ≥ after,
      ∀ m ≥ a+(code (Term.seed x : Term (CodimensionPoint X p) J) false true).length,
      r ((drive (codimensionPointCycle X p) D
        ((code (Term.seed x : Term (CodimensionPoint X p) J) false true).map Prod.fst)
        (fun j => row (S m) (a+j)) (0,0)).2) ≠ 0 := by
  obtain ⟨x,hx,hr⟩ := hit_atom_of_packet_read r w hit
  refine ⟨x,hx,?_⟩
  exact source_hit_window (codimensionPointCycle X p) D r.toAddMonoidHom x hr after

end GSTSConstructionField.QuantaFlux
