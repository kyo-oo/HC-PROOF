import GSTQuantaFlux

/-! Actual Astra Quanta-Flux recurrence schedules a native program with a
nonzero independently certified source read. It does not create that read. -/
namespace GSTSConstructionField.QuantaFlux
open Wave
variable {I J A K : Type*} [AddCommGroup A] [AddCommGroup K]

theorem source_program_window (z : I → A) (D : J → A →+ A)
    (read : A →+ K) (w : Term I J) (hread : read (value z D w) ≠ 0)
    (after : ℕ) :
    ∃ a ≥ after, ∀ m ≥ a+(code w false true).length,
      read ((drive z D ((code w false true).map Prod.fst)
        (fun j => row (S m) (a+j)) (0,0)).2) ≠ 0 := by
  obtain ⟨a, ha, h⟩ := total_program w after
  refine ⟨a, ha, ?_⟩
  intro m hm
  rw [h m hm A z D 0 0]
  simpa using hread

theorem source_hit_window (z : I → A) (D : J → A →+ A)
    (read : A →+ K) (i : I) (hread : read (z i) ≠ 0) (after : ℕ) :
    ∃ a ≥ after, ∀ m ≥ a+(code (Term.seed i : Term I J) false true).length,
      read ((drive z D ((code (Term.seed i : Term I J) false true).map Prod.fst)
         (fun j => row (S m) (a+j)) (0,0)).2) ≠ 0 := by
  apply source_program_window z D read (Term.seed i) _ after
  simpa [value] using hread
end GSTSConstructionField.QuantaFlux
