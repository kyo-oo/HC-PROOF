import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Explicit independent jet banks on actual affine charts. Distinct
incomparable authentic primes supply separators, not externally assumed
geometric source classes. A denominator-clear numerator for each local
normal form is enough: its separator power is a unit at the selected
stalk, while every other term vanishes to the prescribed depth. -/
namespace GSTNativePrimeJetBank
open scoped BigOperators
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

theorem finite_prime_separators (P : I → Ideal R)
    (hp : ∀ i, (P i).IsPrime)
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i) :
    ∃ u : I → R, (∀ i, u i ∉ P i) ∧ (∀ i j, i ≠ j → u i ∈ P j) := by
  classical
  have hex : ∀ i j, ∃ c : R, c ∉ P i ∧ (i ≠ j → c ∈ P j) := by
    intro i j
    by_cases h : i = j
    · exact ⟨1, (P i).ne_top_iff_one.mp (hp i).ne_top, fun hn => (hn h).elim⟩
    · obtain ⟨x,hx,hnot⟩ := SetLike.not_le_iff_exists.mp (hincomp i j h)
      exact ⟨x,hnot,fun _ => hx⟩
  choose c hc using hex
  let u : I → R := fun i => ∏ j, c i j
  refine ⟨u,?_,?_⟩
  · intro i hi
    letI : (P i).IsPrime := hp i
    obtain ⟨j,_,hj⟩ := Ideal.IsPrime.prod_mem_iff.mp hi
    exact (hc i j).1 hj
  · intro i j hne
    exact (P j).mem_of_dvd (Finset.dvd_prod_of_mem (c i) (Finset.mem_univ j))
      ((hc i j).2 hne)

def jetBank (u f : I → R) (D : ℕ) : R :=
  ∑ i, u i ^ D * f i

theorem jetBank_residual (P : I → Ideal R) (u f : I → R) (D : ℕ)
    (hcross : ∀ i j, i ≠ j → u i ∈ P j) (i : I) :
    jetBank u f D - u i^D*f i ∈ (P i)^D := by
  classical
  have he : jetBank u f D - u i^D*f i =
      ∑ j ∈ Finset.univ.erase i, u j^D*f j := by
    unfold jetBank
    rw [← Finset.sum_erase_add Finset.univ (fun j => u j^D*f j) (Finset.mem_univ i)]
    ring
  rw [he]
  apply Submodule.sum_mem
  intro j hj
  exact ((P i)^D).mul_mem_right (f j)
    (Ideal.pow_mem_pow (hcross j i (Finset.mem_erase.mp hj).1) D)

theorem independent_prime_jet_bank (P : I → Ideal R)
    (hp : ∀ i, (P i).IsPrime)
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i)
    (f : I → R) (D : ℕ) :
    ∃ (F : R) (u : I → R), (∀ i, u i ∉ P i) ∧
      (∀ i, F-u i^D*f i ∈ (P i)^D) := by
  obtain ⟨u,hu,hcross⟩ := finite_prime_separators P hp hincomp
  exact ⟨jetBank u f D,u,hu,jetBank_residual P u f D hcross⟩

/-- Lift each actual prime jet to its own genuine local ring. -/
theorem localized_prime_jet (P : Ideal R) [P.IsPrime]
    (F u f : R) (D : ℕ) (hu : u ∉ P)
    (hjet : F-u^D*f ∈ P^D) :
    IsUnit ((algebraMap R (Localization.AtPrime P) u)^D) ∧
    algebraMap R (Localization.AtPrime P) F -
      (algebraMap R (Localization.AtPrime P) u)^D *
        algebraMap R (Localization.AtPrime P) f ∈
          (IsLocalRing.maximalIdeal (Localization.AtPrime P))^D := by
  let φ := algebraMap R (Localization.AtPrime P)
  refine ⟨(IsLocalization.map_units (M := P.primeCompl)
    (Localization.AtPrime P) ⟨u,hu⟩).pow D,?_⟩
  have hl := Ideal.mem_map_of_mem φ hjet
  have hmap : Ideal.map φ (P^D) = (Ideal.map φ P)^D :=
    map_pow (Ideal.mapHom φ) P D
  rw [hmap, IsLocalization.AtPrime.map_eq_maximalIdeal] at hl
  rw [map_sub,map_mul,map_pow] at hl
  exact hl

/-- Any genuine local model can be prepared as a numerator in the actual
affine ring; its omitted denominator is an actual local unit. -/
theorem clear_local_denominator (P : Ideal R) [P.IsPrime]
    (f : Localization.AtPrime P) :
    ∃ (a : R) (v : Localization.AtPrime P), IsUnit v ∧
      algebraMap R (Localization.AtPrime P) a = v*f := by
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj P.primeCompl f
  refine ⟨a, algebraMap R (Localization.AtPrime P) s,
    IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) s,?_⟩
  simpa only [mul_comm] using hs.symm

/-- Simultaneous realization of arbitrary independently specified germs
at the actual incomparable primes, up to independent local units.
No geometric source class, target read, or global completion is assumed. -/
theorem independent_localized_jet_bank (P : I → Ideal R) [∀ i, (P i).IsPrime]
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i)
    (f : ∀ i, Localization.AtPrime (P i)) (D : ℕ) :
    ∃ F : R, ∀ i, ∃ v : Localization.AtPrime (P i), IsUnit v ∧
      algebraMap R (Localization.AtPrime (P i)) F - v*f i ∈
        (IsLocalRing.maximalIdeal (Localization.AtPrime (P i)))^D := by
  have hex : ∀ i, ∃ a : R, ∃ v : Localization.AtPrime (P i), IsUnit v ∧
      algebraMap R (Localization.AtPrime (P i)) a = v*f i :=
    fun i => clear_local_denominator (P i) (f i)
  choose a v hv using hex
  obtain ⟨F,u,hu,hjet⟩ := independent_prime_jet_bank P
    (fun i => inferInstance) hincomp a D
  refine ⟨F,?_⟩
  intro i
  obtain ⟨hunit,hmem⟩ := localized_prime_jet (P i) F (u i) (a i) D (hu i) (hjet i)
  refine ⟨(algebraMap R (Localization.AtPrime (P i)) (u i))^D * v i,
    hunit.mul (hv i).1,?_⟩
  rw [(hv i).2,← mul_assoc] at hmem
  exact hmem

/-- Common denominator for a genuine local affine pencil. -/
theorem clear_two_local_denominators (P : Ideal R) [P.IsPrime]
    (f g : Localization.AtPrime P) :
    ∃ (a b : R) (v : Localization.AtPrime P), IsUnit v ∧
      algebraMap R (Localization.AtPrime P) a = v*f ∧
      algebraMap R (Localization.AtPrime P) b = v*g := by
  obtain ⟨⟨a,s⟩,ha⟩ := IsLocalization.surj P.primeCompl f
  obtain ⟨⟨b,t⟩,hb⟩ := IsLocalization.surj P.primeCompl g
  let φ := algebraMap R (Localization.AtPrime P)
  refine ⟨a*t,b*s,φ s*φ t,?_,?_,?_⟩
  · exact (IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) s).mul
      (IsLocalization.map_units (M := P.primeCompl) (Localization.AtPrime P) t)
  · rw [map_mul,← ha]
    ring
  · rw [map_mul,← hb]
    ring

/-- One genuine affine pencil has all desired local affine-pencil germs
up to ONE unit at each prime, independent of the scalar parameter. -/
theorem independent_localized_jet_pencil (P : I → Ideal R) [∀ i, (P i).IsPrime]
    (hincomp : ∀ i j, i ≠ j → ¬ P j ≤ P i)
    (f g : ∀ i, Localization.AtPrime (P i)) (D : ℕ) :
    ∃ A B : R, ∀ i, ∃ v : Localization.AtPrime (P i), IsUnit v ∧
      ∀ t : R,
        algebraMap R (Localization.AtPrime (P i)) (A+t*B) -
          v*(f i+algebraMap R (Localization.AtPrime (P i)) t*g i) ∈
            (IsLocalRing.maximalIdeal (Localization.AtPrime (P i)))^D := by
  have hex : ∀ i, ∃ a b : R, ∃ v : Localization.AtPrime (P i),
      IsUnit v ∧
        algebraMap R (Localization.AtPrime (P i)) a = v*f i ∧
        algebraMap R (Localization.AtPrime (P i)) b = v*g i :=
    fun i => clear_two_local_denominators (P i) (f i) (g i)
  choose a b v hv using hex
  obtain ⟨u,hu,hcross⟩ := finite_prime_separators P
    (fun i => inferInstance) hincomp
  let A := jetBank u a D
  let B := jetBank u b D
  refine ⟨A,B,?_⟩
  intro i
  let φ := algebraMap R (Localization.AtPrime (P i))
  let V := (φ (u i))^D*v i
  obtain ⟨hunit,ha⟩ := localized_prime_jet (P i) A (u i) (a i) D (hu i)
      (jetBank_residual P u a D hcross i)
  obtain ⟨_,hb⟩ := localized_prime_jet (P i) B (u i) (b i) D (hu i)
      (jetBank_residual P u b D hcross i)
  rw [(hv i).2.1,← mul_assoc] at ha
  rw [(hv i).2.2,← mul_assoc] at hb
  refine ⟨V,hunit.mul (hv i).1,?_⟩
  intro t
  have he : φ (A+t*B)-V*(f i+φ t*g i) =
       (φ A-V*f i)+φ t*(φ B-V*g i) := by
    rw [map_add,map_mul]
    ring
  rw [he]
  exact ((IsLocalRing.maximalIdeal (Localization.AtPrime (P i)))^D).add_mem ha
    (((IsLocalRing.maximalIdeal (Localization.AtPrime (P i)))^D).mul_mem_left (φ t) hb)

end GSTNativePrimeJetBank
