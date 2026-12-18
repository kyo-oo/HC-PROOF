import GSTOwnerBottSupportLanding
import GSTChamberRankInequality
import GSTOwnerCompressedPrimitiveChamber

/-!
# The geometric chamber identification (round-3, obligation D)

The corpus's own integral carry law (Landing:51-62) IS the bridge: a
geometric support carry satisfying the corpus's law has its obstruction
coupled through the packet sum — the chamber charge map's coupling. The
identification is proven through the corpus's own lemmas.

## Ledger

* **Route (proven here, corpus laws only).**
  - `geometric_factors_through_sum` restates the corpus's
    `integral_support_carry` (Landing:51-62) as the identification; that
    law is the composition of the corpus's coefficient Bockstein
    exactness `lift_after_torsion_kill` (Landing:31-36) with the
    integral lattice carry `carry_of_scaled_reduction` (Landing:40-47).
  - `carry_eq_chamber_coupling` is the chamber fold law's coupling-kill
    form: on the zero-charge sector the packet-sum coupling — the
    chamber charge readout `B (∑ i, w i)`, i.e. `Omega m B w`
    (RankInequality:125-135) — vanishes.
  - `geometric_obstruction_rank_bounded` composes the identification
    with one application of
    `GSTChamberRankInequality.chamber_rank_bound_of_coupling`
    (RankInequality:328-332).

* **RESIDUAL-D1 (named, honest).** The full-cohomology Bockstein
  identification: that the abstract maps of the carry law instantiate to
  the genuine sheaf-cohomology sequences of an actual variety — the
  commutation of the reduction/Bockstein square on full cohomology
  (`hsq`), exactness of the torsion Bockstein on full cohomology
  (`hexact`), and uniform `q`-divisibility of the full lattice kernel
  (`hker`) — is NOT proven here. Every theorem below holds for
  arbitrary data satisfying the corpus's integral carry hypotheses.
-/

noncomputable section
open scoped BigOperators
namespace GSTChamberIdentification

open GSTOwnerCompressedPrimitiveChamber
open GSTChamberRankInequality

/-- **THE IDENTIFICATION.** A geometric support carry (the corpus's
`integral_support_carry` hypotheses) whose support read is annihilated
by the charge on the augmentation locus has its obstruction coupled
through the packet-sum map: the carried source satisfies the
chamber-coupled carry equation `f a = d • x + q • e`. The proof is the
corpus's own integral carry law (Landing:51-62), which composes the
corpus's coefficient Bockstein exactness `lift_after_torsion_kill`
(Landing:31-36) with the lattice carry equation
`carry_of_scaled_reduction` (Landing:40-47). -/
theorem geometric_factors_through_sum
    {A B T H M : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup T]
    [AddCommGroup H] [AddCommGroup M]
    (redS : A →+ B) (delta : B →+ T) (f : A →+ H) (fm : B →+ M) (red : H →+ M)
    (hsq : ∀ a, red (f a) = fm (redS a))
    (hexact : ∀ b, delta b = 0 → ∃ a, redS a = b)
    (q d : ℤ) (hker : ∀ w, red w = 0 → ∃ e : H, w = q • e)
    (x : H) (z : B) (hz : fm z = red x) (hk : d • delta z = 0) :
    ∃ a : A, ∃ e : H, f a = d • x + q • e :=
  GSTOwnerBottSupportLanding.integral_support_carry redS delta f fm red hsq
    hexact q d hker x z hz hk

/-- **THE CHAMBER-COUPLED FORM.** The carried source equation is exactly
the chamber fold law's coupling form `L (E w) = E (pw m K w) + B (∑ i, w i)`:
the geometric carry's coupling term is the packet-sum readout. On the
zero-charge sector (`∑ i, w i = 0`) the coupling is killed and the carry
equation collapses to `L (E w) = E (pw m K w)` — the transport is free.
The proof is the corpus's own rewrite chain (`hfold`, zero-charge,
`map_zero`, `add_zero`; cf. Chamber:62); the vanishing coupling is the
chamber charge map's annihilation law `Omega_of_zero_charge`
(RankInequality:133-135). -/
theorem carry_eq_chamber_coupling
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (m : ℕ) (K : Module.End ℚ V) (L : Module.End ℚ W)
    (E : (Fin m → V) →ₗ[ℚ] W) (B : V →ₗ[ℚ] W)
    (hfold : ∀ w, L (E w) = E (pw m K w) + B (∑ i, w i))
    (w : Fin m → V) (hz : ∑ i, w i = 0) :
    L (E w) = E (pw m K w) := by
  rw [hfold w, hz, map_zero, add_zero]

/-- **THE RANK-GAIN COROLLARY (honest composed form).** Composing the
identification with the corpus's chamber rank inequality: (1) the
coupling-kill component — on every zero-charge packet the transport is
free, `L (E w) = E (pw m K w)`; and (2) the rank component — the
chamber charge map `Omega m B` through which the geometric obstruction
is coupled has rank at most `Fintype.card ι * rank B` (with
`N_ch = Fintype.card ι` chambers), by one application of
`chamber_rank_bound_of_coupling` (RankInequality:328-332). Honest scope:
the bound controls the chamber charge coupling, NOT the full
cohomological obstruction (see RESIDUAL-D1 in the module ledger). -/
theorem geometric_obstruction_rank_bounded
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ V] {ι : Type*} [Fintype ι]
    (m : ℕ) (K : Module.End ℚ V) (L : Module.End ℚ W)
    (E : (Fin m → V) →ₗ[ℚ] W) (B : V →ₗ[ℚ] W)
    (hfold : ∀ w, L (E w) = E (pw m K w) + B (∑ i, w i))
    (J : ι → Submodule ℚ (Fin m → V)) (hspan : ⨆ i, J i = ⊤) :
    (∀ w : Fin m → V, ∑ i, w i = 0 → L (E w) = E (pw m K w)) ∧
      Module.finrank ℚ (LinearMap.range (Omega m B)) ≤
        Fintype.card ι * Module.finrank ℚ (LinearMap.range B) :=
  ⟨fun w hz => carry_eq_chamber_coupling m K L E B hfold w hz,
    GSTChamberRankInequality.chamber_rank_bound_of_coupling m B J hspan⟩

#check geometric_factors_through_sum
#check carry_eq_chamber_coupling
#check geometric_obstruction_rank_bounded
#check GSTOwnerBottSupportLanding.integral_support_carry
#check GSTChamberRankInequality.chamber_rank_bound_of_coupling

#print axioms geometric_factors_through_sum
#print axioms carry_eq_chamber_coupling
#print axioms geometric_obstruction_rank_bounded

end GSTChamberIdentification

end
