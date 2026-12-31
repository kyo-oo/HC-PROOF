import GSTNativePrimeJetBank
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! Centered GST patch interaction at actual incomparable generic
branch primes, without assuming that the original prime ideals are
comaximal or replacing branches by closed point evaluations.
The common normalization is a unit at each marked generic stalk.
No Hodge-class comparison is asserted. -/
noncomputable section
namespace GSTNativeCenteredPrimePatch
open scoped BigOperators
open GSTNativePrimeJetBank
variable {R : Type*} [CommRing R]

def cutWave (T u : R) (m : Nat) : R := T^(m*m)-(T^m-u^m)^m

theorem cutWave_zero (P : Ideal R) (T u : R) (m : Nat) (hu:u∈P) :
    cutWave T u m ∈ P^m := by
  have hdiv : u^m ∣ (T^m)^m-(T^m-u^m)^m := by
    simpa only [sub_sub_cancel] using sub_dvd_pow_sub_pow (T^m) (T^m-u^m) m
  unfold cutWave
  rw [pow_mul]
  exact (P^m).mem_of_dvd hdiv (Ideal.pow_mem_pow hu m)

theorem cutWave_unit (P : Ideal R) (T u : R) (m : Nat) (hu:T-u∈P) :
    cutWave T u m - T^(m*m) ∈ P^m := by
  have hd : T-u ∣ T^m-u^m := sub_dvd_pow_sub_pow T u m
  have h := P.mem_of_dvd hd hu
  have hm := Ideal.pow_mem_pow h m
  unfold cutWave
  rw [show T^(m*m)-(T^m-u^m)^m-T^(m*m)= -((T^m-u^m)^m) by ring]
  exact (P^m).neg_mem hm

theorem genuine_prime_patch (P : Fin 3 → Ideal R)
    (hp : ∀ i,(P i).IsPrime)
    (hincomp : ∀ i j,i≠j → ¬ P j ≤ P i) (m : Nat) :
    ∃ T f g:R,
      (∀ i,T∉P i) ∧
      f-T^(m*m) ∈ (P 0)^m ∧ g ∈ (P 0)^m ∧
      f ∈ (P 1)^m ∧ g-T^(m*m) ∈ (P 1)^m ∧
      f-T^(m*m) ∈ (P 2)^m ∧ g-T^(m*m) ∈ (P 2)^m := by
  classical
  obtain ⟨u,hu,hcross⟩ := finite_prime_separators P hp hincomp
  let T := ∑ i,u i
  have hT (i : Fin 3) : T-u i∈P i := by
    have he : T-u i = ∑ j ∈ Finset.univ.erase i,u j := by
      dsimp [T]
      rw [← Finset.sum_erase_add Finset.univ u (Finset.mem_univ i)]
      ring
    rw [he]
    apply Submodule.sum_mem
    intro j hj
    exact hcross j i (Finset.mem_erase.mp hj).1
  have hTne (i : Fin 3) : T∉P i := by
    intro h
    have hh := (P i).sub_mem h (hT i)
    exact hu i (by simpa using hh)
  let W := fun i => cutWave T (u i) m
  have hd (i : Fin 3) : W i-T^(m*m)∈(P i)^m := cutWave_unit (P i) T (u i) m (hT i)
  have hz (i j : Fin 3) (h:i≠j) : W i∈(P j)^m :=
    cutWave_zero (P j) T (u i) m (hcross i j h)
  refine ⟨T,W 0+W 2,W 1+W 2,hTne,?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · convert ((P 0)^m).add_mem (hd 0) (hz 2 0 (by decide)) using 1 <;> ring
  · exact ((P 0)^m).add_mem (hz 1 0 (by decide)) (hz 2 0 (by decide))
  · exact ((P 1)^m).add_mem (hz 0 1 (by decide)) (hz 2 1 (by decide))
  · convert ((P 1)^m).add_mem (hd 1) (hz 2 1 (by decide)) using 1 <;> ring
  · convert ((P 2)^m).add_mem (hz 0 2 (by decide)) (hd 2) using 1 <;> ring
  · convert ((P 2)^m).add_mem (hz 1 2 (by decide)) (hd 2) using 1 <;> ring

def sectionAt (T f g H a b:R) (d:Nat) : R :=
    T^(2*d)*H+a*T^d*f+b*T^d*g+a*b*f*g

def contrast (T f g H a b:R) (d:Nat) : R :=
  sectionAt T f g H a b d - sectionAt T f g H a 0 d -
  sectionAt T f g H 0 b d + sectionAt T f g H 0 0 d

theorem contrast_eq (T f g H a b:R) (d:Nat) :
    contrast T f g H a b d = a*b*f*g := by unfold contrast sectionAt; ring

/-- Exact denominator-free mixed source at the real generic branch primes.
All seven uses of the section family have the same unit normalization. -/
theorem genuine_centered_branch_birth (P : Fin 3 → Ideal R)
    (hp : ∀ i,(P i).IsPrime)
    (hincomp : ∀ i j,i≠j → ¬ P j ≤ P i) (m : Nat) :
    ∃ T f g:R,(∀ i,T∉P i) ∧ ∀ H:R,
      let Z := 4*contrast T f g H 2 1 (m*m)+3*contrast T f g H 1 2 (m*m)
      Z ∈ (P 0)^m ∧ Z ∈ (P 1)^m ∧ Z-14*T^(2*(m*m))∈(P 2)^m := by
  obtain ⟨T,f,g,hT,hf0,hg0,hf1,hg1,hf2,hg2⟩:=genuine_prime_patch P hp hincomp m
  refine ⟨T,f,g,hT,fun H=>?_⟩
  dsimp only
  rw [contrast_eq,contrast_eq,show (4:R)*(2*1*f*g)+3*(1*2*f*g)=14*f*g by ring]
  refine ⟨((P 0)^m).mul_mem_left _ hg0,?_,?_⟩
  · rw [mul_assoc,mul_comm f g,← mul_assoc]
    exact ((P 1)^m).mul_mem_left _ hf1
  · have he : f*g-T^(2*(m*m))=(f-T^(m*m))*g+T^(m*m)*(g-T^(m*m)) := by
      rw [mul_comm 2 (m*m),pow_mul,pow_two]; ring
    have hh := ((P 2)^m).add_mem (((P 2)^m).mul_mem_right g hf2)
      (((P 2)^m).mul_mem_left (T^(m*m)) hg2)
    rw [← he] at hh
    rw [show (14:R)*f*g-14*T^(2*(m*m))=14*(f*g-T^(2*(m*m))) by ring]
    exact ((P 2)^m).mul_mem_left _ hh

/-- In characteristic-zero branch residue (14 survives), the centered
section has an independently authenticated nonzero center residue,
while both incoming actual prime jets vanish. -/
theorem genuine_center_nonzero (P : Fin 3 → Ideal R)
    (hp : ∀ i,(P i).IsPrime)
    (hincomp : ∀ i j,i≠j → ¬ P j ≤ P i) (m : Nat) (hm : m≠0)
    (h14 : (14:R)∉P 2) :
    ∃ T f g:R,(∀ i,T∉P i) ∧ ∀ H:R,
      let Z := 4*contrast T f g H 2 1 (m*m)+3*contrast T f g H 1 2 (m*m)
      Z ∈ (P 0)^m ∧ Z ∈ (P 1)^m ∧ Z∉P 2 := by
  obtain ⟨T,f,g,hT,h⟩:=genuine_centered_branch_birth P hp hincomp m
  refine ⟨T,f,g,hT,fun H=>?_⟩
  obtain ⟨h0,h1,h2⟩:=h H
  refine ⟨h0,h1,?_⟩
  intro hZ
  have h2' := (Ideal.pow_le_self hm) h2
  have hh := (P 2).sub_mem hZ h2'
  have hm2 : (14:R)*T^(2*(m*m)) ∈ P 2 := by simpa only [sub_sub_cancel] using hh
  have hpow : ∀ n:Nat,T^n∉P 2 := by
    intro n
    induction n with
    | zero => simpa using (P 2).ne_top_iff_one.mp (hp 2).ne_top
    | succ n ih =>
      rw [pow_succ]
      intro hz
      exact ((hp 2).mem_or_mem hz).elim ih (hT 2)
  exact ((hp 2).mem_or_mem hm2).elim h14 (hpow _)

/-- Each of the actual generic incoming section values is independent of
the opposite patch, modulo its true ideal power; the center retains
the nonlinear interaction, with a common normalization T^(2d). -/
theorem genuine_prime_interaction (P : Fin 3 → Ideal R)
    (hp : ∀ i,(P i).IsPrime)
    (hincomp : ∀ i j,i≠j → ¬ P j ≤ P i) (m : Nat) :
    ∃ T f g:R,(∀ i,T∉P i) ∧ ∀ H a b:R,
      sectionAt T f g H a b (m*m)-T^(2*(m*m))*(H+a) ∈ (P 0)^m ∧
      sectionAt T f g H a b (m*m)-T^(2*(m*m))*(H+b) ∈ (P 1)^m ∧
      sectionAt T f g H a b (m*m)-T^(2*(m*m))*(H+a+b+a*b) ∈ (P 2)^m := by
  obtain ⟨T,f,g,hT,hf0,hg0,hf1,hg1,hf2,hg2⟩:=genuine_prime_patch P hp hincomp m
  refine ⟨T,f,g,hT,fun H a b=>⟨?_,?_,?_⟩⟩
  · have he : sectionAt T f g H a b (m*m)-T^(2*(m*m))*(H+a)=
        a*T^(m*m)*(f-T^(m*m))+b*T^(m*m)*g+a*b*f*g := by
      unfold sectionAt
      rw [mul_comm 2 (m*m),pow_mul,pow_two]
      ring
    rw [he]
    exact ((P 0)^m).add_mem
      (((P 0)^m).add_mem (((P 0)^m).mul_mem_left _ hf0) (((P 0)^m).mul_mem_left _ hg0))
      (((P 0)^m).mul_mem_left _ hg0)
  · have he : sectionAt T f g H a b (m*m)-T^(2*(m*m))*(H+b)=
        a*T^(m*m)*f+b*T^(m*m)*(g-T^(m*m))+a*b*g*f := by
      unfold sectionAt
      rw [mul_comm 2 (m*m),pow_mul,pow_two]
      ring
    rw [he]
    exact ((P 1)^m).add_mem
      (((P 1)^m).add_mem (((P 1)^m).mul_mem_left _ hf1) (((P 1)^m).mul_mem_left _ hg1))
      (((P 1)^m).mul_mem_left _ hf1)
  · have hfg : f*g-T^(2*(m*m)) ∈ (P 2)^m := by
      have he : f*g-T^(2*(m*m))=(f-T^(m*m))*g+T^(m*m)*(g-T^(m*m)) := by
        rw [mul_comm 2 (m*m),pow_mul,pow_two]
        ring
      rw [he]
      exact ((P 2)^m).add_mem (((P 2)^m).mul_mem_right _ hf2) (((P 2)^m).mul_mem_left _ hg2)
    have he : sectionAt T f g H a b (m*m)-T^(2*(m*m))*(H+a+b+a*b)=
        a*T^(m*m)*(f-T^(m*m))+b*T^(m*m)*(g-T^(m*m))+a*b*(f*g-T^(2*(m*m))) := by
      unfold sectionAt
      rw [mul_comm 2 (m*m),pow_mul,pow_two]
      ring
    rw [he]
    exact ((P 2)^m).add_mem
      (((P 2)^m).add_mem (((P 2)^m).mul_mem_left _ hf2) (((P 2)^m).mul_mem_left _ hg2))
      (((P 2)^m).mul_mem_left _ hfg)

def primeSeam (P : Fin 3 → Ideal R) (m:Nat)
    (L : R ⧸ (P 0)^m → ℚ) (Rr : R ⧸ (P 1)^m → ℚ) (base:ℚ) (f:R) : ℚ :=
  L (Ideal.Quotient.mk ((P 0)^m) f)+ Rr (Ideal.Quotient.mk ((P 1)^m) f)+base

def primeChargeContrast (charge:R→ℚ) (T f g H a b:R) (d:Nat) : ℚ :=
  charge (sectionAt T f g H a b d)-charge (sectionAt T f g H a 0 d)-
  charge (sectionAt T f g H 0 b d)+charge (sectionAt T f g H 0 0 d)

/-- Any independent nonlinear incoming charges on the actual generic-prime
ideal-power quotients cancel; the phase normalization is common. -/
theorem genuine_prime_seam_cancel (P : Fin 3 → Ideal R)
    (hp : ∀ i,(P i).IsPrime)
    (hincomp : ∀ i j,i≠j → ¬ P j ≤ P i) (m : Nat) :
    ∃ T f g:R,(∀ i,T∉P i) ∧ ∀ H a b:R,
      ∀ (L:R ⧸ (P 0)^m→ℚ) (Rr:R ⧸ (P 1)^m→ℚ) (base:ℚ),
      primeChargeContrast (primeSeam P m L Rr base) T f g H a b (m*m)=0 := by
  obtain ⟨T,f,g,hT,h⟩:=genuine_prime_interaction P hp hincomp m
  refine ⟨T,f,g,hT,fun H a b L Rr base=>?_⟩
  have hL (a b:R) : Ideal.Quotient.mk ((P 0)^m) (sectionAt T f g H a b (m*m)) =
      Ideal.Quotient.mk ((P 0)^m) (T^(2*(m*m))*(H+a)) :=
    Ideal.Quotient.eq.mpr (h H a b).1
  have hR (a b:R) : Ideal.Quotient.mk ((P 1)^m) (sectionAt T f g H a b (m*m)) =
      Ideal.Quotient.mk ((P 1)^m) (T^(2*(m*m))*(H+b)) :=
    Ideal.Quotient.eq.mpr (h H a b).2.1
  simp only [primeChargeContrast,primeSeam,hL,hR,add_zero]
  ring

#print axioms genuine_prime_patch
#print axioms genuine_centered_branch_birth
#print axioms genuine_center_nonzero
#print axioms genuine_prime_interaction
#print axioms genuine_prime_seam_cancel
end GSTNativeCenteredPrimePatch
