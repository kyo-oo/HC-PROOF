import GSTOwnerMatchingWaveBirth

/-!
# Owner GST affine world-chain and finite quotient source return

The affine slot shift is a twisted periodic wave. Its fixed-period arithmetic
forces a complete m² return; a premature period is impossible. Combine with
the owner's actual finite-dominant return and quotient geometry using the
explicit mixed primitive source sectors. The scheme-level quotient and Betti
comparison are the separately described geometry, not asserted by the
algebraic compiler alone.
-/

namespace GSTOwnerAffineQuotientWave

/-- An affine marked period cannot return in the middle of a partial turn.
The elementary gcd proof avoids any appeal to factorization. -/
theorem fullSquarePeriod_of_div_gcd (m k : ℕ) (hm : 0 < m)
    (h : m ∣ k / m.gcd k) : m*m ∣ k := by
  have hp : 0 < m.gcd k := Nat.gcd_pos_of_pos_left k hm
  have hc := Nat.coprime_div_gcd_div_gcd hp
  have hdiv : m/m.gcd k ∣ k/m.gcd k :=
    dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m k)) h
  have h1 := hc.eq_one_of_dvd hdiv
  have heq : m.gcd k=m := by
    have he := Nat.div_mul_cancel (Nat.gcd_dvd_left m k)
    rw [h1, one_mul] at he
    exact he
  rw [heq] at h
  have hmk : m ∣ k := (Nat.gcd_eq_left_iff_dvd).mp heq
  have hh := Nat.mul_dvd_mul_left m h
  rwa [Nat.mul_div_cancel' hmk] at hh

section TwistedChain
variable {A : Type*} [AddCommGroup A]

/-- Every full turn of the dimensionless slot chain contributes one marked
translation charge. This is the recursive owner-world transport law. -/
theorem twistedChain_iterate (f : ℕ → A) (m : ℕ) (tau : A)
    (h : ∀ i, f (i+m)=f i+tau) (i n : ℕ) :
    f (i+m*n)=f i+n • tau := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h, ih, succ_nsmul, add_assoc]

/-- A fixed affine chain can have no period strictly between zero and m².
The twisted shift on the actual cyclic product is obtained by taking a length-m
window of this periodic lift. -/
theorem fixedTwistedChain_period (f : ℕ → A) (m k : ℕ) (tau : A)
    (hm : 0 < m) (ht : addOrderOf tau=m)
    (hshift : ∀ i, f (i+m)=f i+tau)
    (hfixed : ∀ i, f (i+k)=f i) : m*m ∣ k := by
  have hk : ∀ i, f (i+k)=f i+(0:A) := by intro i; simp [hfixed]
  have heq : m*(k/m.gcd k)=k*(m/m.gcd k) := by
    calc
      _ = (m/m.gcd k*m.gcd k)*(k/m.gcd k) := by
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_left m k)]
      _ = (k/m.gcd k*m.gcd k)*(m/m.gcd k) := by ring
      _ = _ := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right m k)]
  have h1 := twistedChain_iterate f m tau hshift 0 (k/m.gcd k)
  have h2 := twistedChain_iterate f k 0 hk 0 (m/m.gcd k)
  rw [heq, h2, nsmul_zero, add_zero] at h1
  have hz : (k/m.gcd k) • tau = 0 := by
    apply add_left_cancel (a := f 0)
    simpa using h1.symm
  have hdvd := (addOrderOf_dvd_iff_nsmul_eq_zero).2 hz
  rw [ht] at hdvd
  exact fullSquarePeriod_of_div_gcd m k hm hdvd

theorem fixedTwistedChain_impossible_before_return (f : ℕ → A) (m k : ℕ) (tau : A)
    (hm : 0 < m) (hk : 0 < k) (hlt : k < m*m) (ht : addOrderOf tau=m)
    (hshift : ∀ i, f (i+m)=f i+tau) : ¬ ∀ i, f (i+k)=f i := by
  intro hfixed
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hk (fixedTwistedChain_period f m k tau hm ht hshift hfixed))
end TwistedChain

section AffineMarkReduction
variable {H A : Type*} [Fintype H] [Group H] [AddCommGroup A]

/-- A division point of the total affine mark recenters every deck
translation to full-cardinality torsion. The cocycle identity alone
supplies the exact signed cancellation, even for nonabelian deck groups. -/
theorem affine_marks_torsion_after_recenter (L : H → A →+ A) (t : H → A)
    (hc : ∀ g h, t (g*h)=L g (t h)+t g)
    (a : A) (ha : Fintype.card H • a=∑ h, t h) (g : H) :
    Fintype.card H • (L g a+t g-a)=0 := by
  classical
  have hsum : (∑ h, t h)=L g (∑ h, t h)+Fintype.card H • t g := by
    calc
      _ = ∑ h, t (g*h) := (Equiv.sum_comp (Equiv.mulLeft g) t).symm
      _ = _ := by simp only [hc, Finset.sum_add_distrib, map_sum, Finset.sum_const, Finset.card_univ]
  rw [nsmul_sub, nsmul_add, ← map_nsmul, ha, ← hsum, sub_self]

/-- A full-cardinality congruence choice fixes every torsion mark. -/
theorem congruenceEnd_fixes_mark (D : A →+ A) (m : ℕ) (t : A)
    (ht : m • t=0) : t+m • D t=t := by
  rw [← map_nsmul, ht, map_zero, add_zero]

/-- The congruence-endomorphism commutes with the complete affine navigation
law if its increment commutes with the linear part. -/
theorem congruenceEnd_affine_commutes (D L : A →+ A) (m : ℕ) (t x : A)
    (ht : m • t=0) (hc : ∀ y, D (L y)=L (D y)) :
    (L x+t)+m • D (L x+t)=L (x+m • D x)+t := by
  rw [map_add, hc, nsmul_add, ← map_nsmul D m t, ht, map_zero, add_zero,
    map_add, map_nsmul]
  abel

#print axioms affine_marks_torsion_after_recenter
#print axioms congruenceEnd_affine_commutes
end AffineMarkReduction

section NativeQuotient
variable {G I A B Z C : Type*} [Fintype G]
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  [AddCommGroup Z] [Module ℚ Z] [AddCommGroup C] [Module ℚ C]

/-- Actual finite native wave average, with its one finite cardinal scale. -/
noncomputable def waveAverage (act : G → B →ₗ[ℚ] B) : B →ₗ[ℚ] B :=
  (Fintype.card G : ℚ)⁻¹ • ∑ g, act g

/-- An invariant ambient class is exactly retained by averaging. -/
theorem waveAverage_fixed (act : G → B →ₗ[ℚ] B) (hG : 0 < Fintype.card G)
    (x : B) (hx : ∀ g, act g x=x) : waveAverage act x=x := by
  classical
  have hn : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hG)
  simp only [waveAverage, LinearMap.smul_apply, LinearMap.sum_apply, hx, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- A quotient's actual proper pushforward at its original target. -/
noncomputable def nativeQuotientReturn (n : ℕ) (push : A →ₗ[ℚ] Z) : A →ₗ[ℚ] Z :=
  (n:ℚ)⁻¹ • push

/-- The canonical finite-cover norm turns an actual native source on the
cover into the precise average in the original destination's pullback.
The norm equality is the actual geometric finite-cover interface. -/
theorem nativeQuotientReturn_pull_class (clX : A →ₗ[ℚ] B) (clY : Z →ₗ[ℚ] C)
    (push : A →ₗ[ℚ] Z) (pull : C →ₗ[ℚ] B) (act : G → B →ₗ[ℚ] B)
    (hnorm : ∀ z, pull (clY (push z))=∑ g, act g (clX z)) (z : A) :
    pull (clY (nativeQuotientReturn (Fintype.card G) push z))=waveAverage act (clX z) := by
  classical
  simp [nativeQuotientReturn, waveAverage, LinearMap.sum_apply, hnorm]

/-- The old independent-sector packet frame descends to every invariant
source in its finite native span. No invariant algebraic target is given
as an assumption: the only input is the cover's independently born frame. -/
theorem invariant_frame_return (clX : A →ₗ[ℚ] B) (clY : Z →ₗ[ℚ] C)
    (push : A →ₗ[ℚ] Z) (pull : C →ₗ[ℚ] B) (act : G → B →ₗ[ℚ] B)
    (hnorm : ∀ z, pull (clY (push z))=∑ g, act g (clX z))
    (hG : 0 < Fintype.card G) (z : I → A) (x : B)
    (hx : x ∈ Submodule.span ℚ (Set.range (fun i => clX (z i))))
    (hfixed : ∀ g, act g x=x) :
    x ∈ Submodule.span ℚ (Set.range (fun i =>
      pull (clY (nativeQuotientReturn (Fintype.card G) push (z i))))) := by
  have hmap : waveAverage act x ∈ Submodule.map (waveAverage act)
      (Submodule.span ℚ (Set.range (fun i => clX (z i)))) := ⟨x,hx,rfl⟩
  rw [Submodule.map_span, ← Set.range_comp, waveAverage_fixed act hG x hfixed] at hmap
  have heq : (⇑(waveAverage act) ∘ fun i => clX (z i)) =
      (fun i => pull (clY (nativeQuotientReturn (Fintype.card G) push (z i)))) := by
    funext i
    exact (nativeQuotientReturn_pull_class clX clY push pull act hnorm (z i)).symm
  rw [heq] at hmap
  exact hmap

/-- The original destination cycle itself exists for every invariant lift in
our constructed finite source frame; no replacement carrier is retained. -/
theorem actual_quotient_source_of_invariant_frame (clX : A →ₗ[ℚ] B) (clY : Z →ₗ[ℚ] C)
    (push : A →ₗ[ℚ] Z) (pull : C →ₗ[ℚ] B) (act : G → B →ₗ[ℚ] B)
    (hnorm : ∀ z, pull (clY (push z))=∑ g, act g (clX z))
    (hG : 0 < Fintype.card G) (hpull : Function.Injective pull)
    (z : I → A) (target : C)
    (hx : pull target ∈ Submodule.span ℚ (Set.range (fun i => clX (z i))))
    (hfixed : ∀ g, act g (pull target)=pull target) : ∃ w : Z, clY w=target := by
  have h := invariant_frame_return clX clY push pull act hnorm hG z (pull target) hx hfixed
  have hr : Submodule.span ℚ (Set.range (fun i =>
      pull (clY (nativeQuotientReturn (Fintype.card G) push (z i))))) ≤
      LinearMap.range (pull.comp clY) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨nativeQuotientReturn (Fintype.card G) push (z i), rfl⟩
  obtain ⟨w, hw⟩ := hr h
  exact ⟨w, hpull hw⟩

/-- The finite average transports the original raising/death law exactly. -/
theorem waveAverage_commutes (act : G → B →ₗ[ℚ] B) (L : B →ₗ[ℚ] B)
    (h : ∀ g x, L (act g x)=act g (L x)) (x : B) :
    L (waveAverage act x)=waveAverage act (L x) := by
  classical
  simp [waveAverage, LinearMap.sum_apply, map_sum, map_smul, h]

/-- The averaged source remains in the actual primitive kernel whenever the
owner's group navigation commutes with the primitive operator. -/
theorem waveAverage_primitive (act : G → B →ₗ[ℚ] B) (L : B →ₗ[ℚ] B)
    (h : ∀ g x, L (act g x)=act g (L x)) (x : B) (hx : L x=0) :
    L (waveAverage act x)=0 := by
  rw [waveAverage_commutes act L h, hx, map_zero]

section GroupWave
variable [Group G]

/-- Genuine finite group navigation makes the wave average invariant;
left multiplication permutes the entire finite address list. -/
theorem waveAverage_invariant (act : G →* Module.End ℚ B) (x : B) (g : G) :
    act g (waveAverage act x)=waveAverage act x := by
  classical
  simp only [waveAverage, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  congr 1
  calc
    _ = ∑ h : G, act (g*h) x := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [map_mul, Module.End.mul_apply]
    _ = ∑ h : G, act h x := Equiv.sum_comp (Equiv.mulLeft g) (fun h => act h x)

/-- The complete owner average is a true idempotent source projector. -/
theorem waveAverage_idempotent (act : G →* Module.End ℚ B) (x : B) :
    waveAverage act (waveAverage act x)=waveAverage act x :=
  waveAverage_fixed act Fintype.card_pos _ (fun g => waveAverage_invariant act x g)
end GroupWave

section CongruenceSpectrum
variable {K : Type*} [Field K] [CharZero K]

/-- Exact owner affine-lattice avoidance: a nonzero spectral polynomial
cannot vanish on every integer parameter in the required congruence grid.
The field may be the actual complex coefficient field of the CM graph. -/
theorem nonzero_on_affine_integer_grid (p : MvPolynomial I K) (hp : p≠0)
    (offset : I → K) (step : K) (hs : step≠0) :
    ∃ a : I → ℤ, MvPolynomial.eval (fun i => offset i+step*(a i : K)) p≠0 := by
  classical
  by_contra! h
  apply hp
  let s := fun i => Set.range (fun a : ℤ => offset i+step*(a:K))
  have hinf : ∀ i, (s i).Infinite := by
    intro i
    apply Set.infinite_range_of_injective
    intro a b hab
    have hh : step*(a:K)=step*(b:K) := add_left_cancel hab
    exact Int.cast_injective (mul_left_cancel₀ hs hh)
  apply MvPolynomial.funext_set s hinf
  intro x hx
  have hxi : ∀ i, ∃ a : ℤ, offset i+step*(a:K)=x i := fun i => hx i (Set.mem_univ i)
  choose a ha using hxi
  have heq : (fun i => offset i+step*(a i : K))=x := funext ha
  rw [← heq, h]
  simp

/-- Simultaneous finite spectral constraints (determinant, pairwise gaps,
nonzero seed coordinates) can be avoided with ONE integer congruence tuple. -/
theorem avoid_all_affine_spectral_zeros {J : Type*} [Fintype J]
    (p : J → MvPolynomial I K) (hp : ∀ j, p j≠0)
    (offset : I → K) (step : K) (hs : step≠0) :
    ∃ a : I → ℤ, ∀ j, MvPolynomial.eval (fun i => offset i+step*(a i:K)) (p j)≠0 := by
  classical
  have hprod : (∏ j, p j)≠0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hp j)
  obtain ⟨a,ha⟩ := nonzero_on_affine_integer_grid (∏ j,p j) hprod offset step hs
  rw [map_prod] at ha
  exact ⟨a, fun j => Finset.prod_ne_zero_iff.mp ha j (Finset.mem_univ j)⟩
/-- A genuine finite native source frame admits one integer seed whose
readout is nonzero at every channel, with no prescribed seed assumption. -/
theorem native_seed_all_readouts {J : Type*} [Fintype I] [Fintype J]
    (v : J → I → K) (hv : ∀ j, ∃ i, v j i≠0) :
    ∃ a : I → ℤ, ∀ j, (∑ i, (a i : K)*v j i)≠0 := by
  classical
  let p : J → MvPolynomial I K := fun j => ∑ i, MvPolynomial.C (v j i)*MvPolynomial.X i
  have hp : ∀ j, p j≠0 := by
    intro j h
    obtain ⟨i,hi⟩ := hv j
    have he := congrArg (MvPolynomial.eval (fun k : I => if k=i then (1:K) else 0)) h
    simp [p, mul_ite, hi] at he
  obtain ⟨a,ha⟩ := avoid_all_affine_spectral_zeros p hp (fun _=>0) 1 one_ne_zero
  refine ⟨a,fun j=>?_⟩
  simpa [p, mul_comm] using ha j

#print axioms native_seed_all_readouts
end CongruenceSpectrum

#print axioms nonzero_on_affine_integer_grid
#print axioms avoid_all_affine_spectral_zeros

#print axioms actual_quotient_source_of_invariant_frame
#print axioms waveAverage_primitive
#print axioms waveAverage_idempotent

#print axioms fullSquarePeriod_of_div_gcd
#print axioms fixedTwistedChain_impossible_before_return
#print axioms nativeQuotientReturn_pull_class
#print axioms invariant_frame_return
end NativeQuotient
end GSTOwnerAffineQuotientWave
