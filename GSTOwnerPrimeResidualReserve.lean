import GSTPersistentDFoldCore

/-! # Infinite GST residual reserve

The backwards-coordinate direct union of the prime-power conic
jets is a finite-support carrier on Nat, with the surjective
backwards shift. This file checks its cardinal algebra. The actual
finite quotient and prime-power geometric identification are
derived separately in owner-prime-jet/proof.md.
-/
noncomputable section
namespace GSTOwnerPrimeResidualReserve

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

abbrev ResidualReserve (V : Type*) [Zero V] := ℕ →₀ V

def back : Module.End R (ResidualReserve V) :=
  Finsupp.lcomapDomain Nat.succ Nat.succ_injective

def lift : Module.End R (ResidualReserve V) := Finsupp.lmapDomain V R Nat.succ

theorem back_lift (v : ResidualReserve V) :
    back (R := R) (lift (R := R) v) = v :=
  Finsupp.leftInverse_lcomapDomain_mapDomain Nat.succ Nat.succ_injective v

theorem back_surjective :
    Function.Surjective (back (R := R) (V := V)) :=
  fun v => ⟨lift v,back_lift v⟩

theorem back_power_surjective (k : ℕ) :
    Function.Surjective (back (R := R) (V := V) ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact fun x => ⟨x,rfl⟩
  | succ k ih =>
    rw [pow_succ]
    exact ih.comp back_surjective

theorem back_apply (v : ResidualReserve V) (i : ℕ) :
    back (R := R) v i = v (i+1) := rfl

theorem back_power_apply (k : ℕ) (v : ResidualReserve V) (i : ℕ) :
    (back (R := R) ^ k) v i = v (i+k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,back_apply,ih]
    congr 1
    omega

/-- Every packet is finite and eventually vanishes under backwards
navigation, even though there is no common death depth in a
nonzero reserve. This is not a uniform nilpotence claim. -/
theorem back_locally_nilpotent (v : ResidualReserve V) :
    ∃ k, (back (R := R) ^ k) v = 0 := by
  classical
  let k := v.support.sup id + 1
  refine ⟨k,?_⟩
  ext i
  rw [back_power_apply,Finsupp.zero_apply]
  apply Finsupp.notMem_support_iff.mp
  intro hi
  have hh := Finset.le_sup (f := id) hi
  dsimp [k] at hh
  omega

theorem no_uniform_death (v : V) (hv : v ≠ 0) (k : ℕ) :
    (back (R := R) (V := V)) ^ k ≠ 0 := by
  intro h
  have hc := congrArg (fun f : Module.End R (ResidualReserve V) =>
    f (Finsupp.single k v) 0) h
  rw [back_power_apply] at hc
  exact hv (by simpa using hc)

section Receiver
variable {W : Type*} [AddCommGroup W] [Module R W]

/-- Naturality along every finite signed cardinal address. -/
theorem back_power_natural (r : ResidualReserve V →ₗ[R] W)
    (E : Module.End R W)
    (hnat : ∀ z, r (back (R := R) z) = E (r z)) (k : ℕ) (z : ResidualReserve V) :
    r ((back (R := R) ^ k) z) = (E^k) (r z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,hnat,ih,pow_succ',Module.End.mul_apply]

/-- An actual finite-depth N-cohomology receiver intertwining the
prime-cardinal navigation kills the entire permanent residual.
The shift-compatible actual geometric read is the substantive
input; a merely chosen projection is not assumed to satisfy it. -/
theorem bounded_receiver_zero (r : ResidualReserve V →ₗ[R] W)
    (E : Module.End R W)
    (hnat : ∀ z, r (back (R := R) z) = E (r z))
    (k : ℕ) (hnil : E^k = 0) : r = 0 := by
  apply LinearMap.ext
  intro z
  obtain ⟨y,hy⟩ := back_power_surjective (R := R) (V := V) k z
  rw [← hy,back_power_natural r E hnat,hnil,LinearMap.zero_apply,LinearMap.zero_apply]

/-- If a genuinely compatible bounded receiver retains even
the zero-address read of the original world, then its source
residue module is zero. -/
theorem original_residual_zero_of_receiver (r : ResidualReserve V →ₗ[R] W)
    (read : W →ₗ[R] V) (E : Module.End R W)
    (hnat : ∀ z, r (back (R := R) z) = E (r z))
    (k : ℕ) (hnil : E^k = 0)
    (hread : ∀ v, read (r (Finsupp.single 0 v)) = v) : ∀ v : V, v = 0 := by
  have h := bounded_receiver_zero r E hnat k hnil
  intro v
  simpa [h] using (hread v).symm

end Receiver

#print axioms back_lift
#print axioms back_power_surjective
#print axioms back_locally_nilpotent
#print axioms no_uniform_death
#print axioms bounded_receiver_zero
#print axioms original_residual_zero_of_receiver

end GSTOwnerPrimeResidualReserve
