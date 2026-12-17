import GSTOwnerBottSupportLanding
import GSTCanonicalGenuineFamily

/-!
# The audit's separation counterexample (round-3, defects 1+2)
`ell • a` has the same rational span as `a` but zero modular read.
Any separation law transferring span-equality to read-equality is false.
-/

noncomputable section
namespace GSTIntegralCycleBirth
open GSTCanonicalGenuineFamily

/-- **THE AUDIT'S COUNTEREXAMPLE, PROVEN.**  Any putative separation law that
transfers rational-span equality to read equality forces every read to
vanish: `ell • a` has the same rational span as `a`, but the read of
`ell • a` is `red (ell • a) = 0`, so the law identifies `red a` with `0`. -/
theorem naive_separation_forces_read_zero
    {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [Module ℚ C]
    (red : A →+ B) (ell : ℕ) (hell : 0 < ell)
    (hB : ∀ b, (ell:ℤ) • b = 0) (iota : A →+ C)
    (hread : ∀ a b : A, Submodule.span ℚ {iota a} = Submodule.span ℚ {iota b} →
      red a = red b) :
    ∀ a : A, red a = 0 := by
  intro a
  -- THE RATIONALIZATION BRIDGE: through `iota` the integer scaling is a
  -- rational scaling (`Int.cast_smul_eq_zsmul`, the same bridge as in
  -- `GSTChartExactnessFiniteWorld.rational_source_read_vanishes`), so on
  -- the rational side `ell` acts as the nonzero scalar `((ell : ℤ) : ℚ)`.
  have hiota : iota ((ell:ℤ) • a) = ((ell:ℤ) : ℚ) • iota a := by
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
  have hE : ((ell:ℤ) : ℚ) ≠ 0 := by
    rw [Int.cast_natCast]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hell)
  -- SPAN PRESERVATION (the span half of the counterexample): the
  -- `ell`-scaled cycle has the same rational span as the original one,
  -- because `ell ≠ 0` is a unit in characteristic zero.  Both inclusions
  -- are closed by explicit span-singleton witnesses.
  have key : red ((ell:ℤ) • a) = red a := hread _ _ (by
    ext z
    constructor
    · intro hz
      rw [Submodule.mem_span_singleton] at hz ⊢
      obtain ⟨q, hq⟩ := hz
      rw [hiota] at hq
      refine ⟨q * ((ell:ℤ) : ℚ), ?_⟩
      rw [← smul_smul]
      exact hq
    · intro hz
      rw [Submodule.mem_span_singleton] at hz ⊢
      obtain ⟨q, hq⟩ := hz
      refine ⟨q * (((ell:ℤ) : ℚ))⁻¹, ?_⟩
      rw [hiota, smul_smul, mul_assoc, inv_mul_cancel₀ hE, mul_one]
      exact hq)
  -- READ ANNIHILATION (the read half of the counterexample): additivity
  -- turns the integer scaling into an integer scalar on the read side,
  -- and `ell`-torsion kills it.
  have zero' : red ((ell:ℤ) • a) = 0 := by
    rw [map_zsmul, hB]
  rw [← key, zero']

end GSTIntegralCycleBirth
end -- noncomputable section
