import GSTOwnerPrimeResidualReserve

/-! Actual native covariance defects can be collected in one finite
owner backward-navigation return. The geometric defect relation and
terminal detector silence are independent inputs, not a source theorem. -/
noncomputable section
namespace GSTNativePrimeReceiverDefect
open GSTOwnerPrimeResidualReserve

variable {V A B : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]

def correction (P : ResidualReserve V → A) (N : Module.End ℚ A) :
    ℕ → ResidualReserve V → A
  | 0, _ => 0
  | k+1, z => P (lift (R:=ℚ) z) + N (correction P N k (lift (R:=ℚ) z))

theorem return_decomposition
    (cl : A →ₗ[ℚ] B) (N : Module.End ℚ A) (E : Module.End ℚ B)
    (s : ResidualReserve V → B) (P : ResidualReserve V → A)
    (hnat : ∀ a, cl (N a) = E (cl a))
    (hgeom : ∀ z, s (back (R:=ℚ) z) = E (s z) + cl (P z))
    (k : ℕ) (z : ResidualReserve V) :
    s z = (E^k) (s ((lift (R:=ℚ) ^ k) z)) +
      cl (correction P N k z) := by
  induction k generalizing z with
  | zero => simp [correction]
  | succ k ih =>
    have h := hgeom (lift (R:=ℚ) z)
    rw [back_lift] at h
    rw [h, ih (lift (R:=ℚ) z), map_add, correction, map_add, hnat,
      pow_succ' E, Module.End.mul_apply, pow_succ (lift (R:=ℚ)), Module.End.mul_apply]
    abel

theorem explicit_detector_hit
    (cl : A →ₗ[ℚ] B) (N : Module.End ℚ A) (E : Module.End ℚ B)
    (s : ResidualReserve V → B) (P : ResidualReserve V → A)
    (hnat : ∀ a, cl (N a) = E (cl a))
    (hgeom : ∀ z, s (back (R:=ℚ) z) = E (s z) + cl (P z))
    (q : B →ₗ[ℚ] ℚ) (k : ℕ) (z : ResidualReserve V)
    (hsee : q (s z) ≠ 0) (hterminal : q ((E^k) (s ((lift (R:=ℚ)^k) z))) = 0) :
    q (cl (correction P N k z)) ≠ 0 := by
  have h := congrArg q (return_decomposition cl N E s P hnat hgeom k z)
  rw [map_add,hterminal,zero_add] at h
  exact h ▸ hsee

/-- Only the finitely many actual local geometric defects appearing in
this target's backward history are consumed. -/
theorem return_of_finite_chain
    (cl : A →ₗ[ℚ] B) (N : Module.End ℚ A) (E : Module.End ℚ B)
    (s : ResidualReserve V → B) (P : ResidualReserve V → A)
    (hnat : ∀ a, cl (N a) = E (cl a))
    (k : ℕ) (z : ResidualReserve V)
    (hgeom : ∀ i<k, s ((lift (R:=ℚ)^i) z) =
      E (s ((lift (R:=ℚ)^(i+1)) z)) + cl (P ((lift (R:=ℚ)^(i+1)) z))) :
    s z = (E^k) (s ((lift (R:=ℚ)^k) z)) +
      cl (correction P N k z) := by
  induction k generalizing z with
  | zero => simp [correction]
  | succ k ih =>
    have hh := hgeom 0 (by omega)
    simp only [pow_zero, Module.End.one_apply, zero_add,pow_one] at hh
    have hnext : ∀ i<k,
        s ((lift (R:=ℚ)^i) (lift (R:=ℚ) z)) =
        E (s ((lift (R:=ℚ)^(i+1)) (lift (R:=ℚ) z))) +
          cl (P ((lift (R:=ℚ)^(i+1)) (lift (R:=ℚ) z))) := by
      intro i hi
      simpa only [pow_succ,Module.End.mul_apply] using hgeom (i+1) (by omega)
    rw [hh, ih _ hnext, map_add, correction, map_add, hnat,
      pow_succ' E, Module.End.mul_apply, pow_succ (lift (R:=ℚ)), Module.End.mul_apply]
    abel

theorem finite_chain_detector_hit
    (cl : A →ₗ[ℚ] B) (N : Module.End ℚ A) (E : Module.End ℚ B)
    (s : ResidualReserve V → B) (P : ResidualReserve V → A)
    (hnat : ∀ a, cl (N a) = E (cl a))
    (q : B →ₗ[ℚ] ℚ) (k : ℕ) (z : ResidualReserve V)
    (hgeom : ∀ i<k, s ((lift (R:=ℚ)^i) z) =
      E (s ((lift (R:=ℚ)^(i+1)) z)) + cl (P ((lift (R:=ℚ)^(i+1)) z)))
    (hsee : q (s z) ≠ 0) (hterminal : q ((E^k) (s ((lift (R:=ℚ)^k) z))) = 0) :
    q (cl (correction P N k z)) ≠ 0 := by
  have h := congrArg q (return_of_finite_chain cl N E s P hnat k z hgeom)
  rw [map_add,hterminal,zero_add] at h
  exact h ▸ hsee

#print axioms return_decomposition
#print axioms explicit_detector_hit
#print axioms finite_chain_detector_hit
end GSTNativePrimeReceiverDefect
