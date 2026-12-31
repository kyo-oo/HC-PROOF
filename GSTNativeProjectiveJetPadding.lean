import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic

/-! Actual projective homogeneous section padding at arbitrary native
jet depth, with exact identity on genuine degree-zero chart fractions. -/
namespace GSTNativeProjectiveJetPadding
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ K : Type*} [CommRing K]

abbrev grade := MvPolynomial.homogeneousSubmodule σ K
abbrev Chart (a : σ) :=
  HomogeneousLocalization.Away (grade (σ:=σ) (K:=K)) (X a : MvPolynomial σ K)
abbrev Loc (a : σ) :=
  Localization.Away (X a : MvPolynomial σ K)

noncomputable def frac (a : σ) (d : ℕ) (p : MvPolynomial σ K)
    (hp : p.IsHomogeneous d) : Chart (K:=K) a :=
  HomogeneousLocalization.Away.mk _ (isHomogeneous_X K a) d p
    (by
      change p.IsHomogeneous (d • (1 : ℕ))
      simpa using hp)

noncomputable def invAxis (a : σ) : Loc (K:=K) a :=
  IsLocalization.Away.invSelf (X a : MvPolynomial σ K)

theorem frac_val (a : σ) (d : ℕ) (p : MvPolynomial σ K) (hp : p.IsHomogeneous d) :
    (frac a d p hp).val = algebraMap (MvPolynomial σ K) (Loc (K:=K) a) p *
      (invAxis (K:=K) a)^d := by
  let M := algebraMap (MvPolynomial σ K) (Loc (K:=K) a)
  let u := invAxis (K:=K) a
  have hu : M (X a) * u = 1 :=
    IsLocalization.Away.mul_invSelf (X a : MvPolynomial σ K)
  have h : (frac a d p hp).val * (M (X a))^d = M p := by
    change (frac a d p hp).val *
      (algebraMap (MvPolynomial σ K) (Loc (K:=K) a) (X a))^d =
      algebraMap (MvPolynomial σ K) (Loc (K:=K) a) p
    change Localization.mk p (⟨X a^d,⟨d,rfl⟩⟩ : Submonoid.powers (X a : MvPolynomial σ K)) *
      (algebraMap (MvPolynomial σ K) (Loc (K:=K) a) (X a))^d = _
    rw [Localization.mk_eq_mk'_apply, ← map_pow]
    exact IsLocalization.mk'_spec (M := Submonoid.powers (X a : MvPolynomial σ K))
      (S := Loc (K:=K) a) p ⟨X a^d,⟨d,rfl⟩⟩
  change (frac a d p hp).val = M p * u^d
  calc
    _ = (frac a d p hp).val * (M (X a)*u)^d := by rw [hu,one_pow,mul_one]
    _ = _ := by rw [mul_pow,← mul_assoc,h]

noncomputable def padded (g : MvPolynomial σ K) (d e N : ℕ) (a b : σ) :=
  g^e * (X a)^(N-(e*d+1)) * X b

theorem padded_homogeneous (g : MvPolynomial σ K) (d e N : ℕ) (a b : σ)
    (hg : g.IsHomogeneous d) (hN : e*d+1 ≤ N) :
    (padded g d e N a b).IsHomogeneous N := by
  unfold padded
  convert ((hg.pow e).mul (isHomogeneous_X_pow a (N-(e*d+1)))).mul
    (isHomogeneous_X K b) using 1 <;> simp only [Nat.nsmul_eq_mul, Nat.mul_comm d e] <;> omega

theorem padded_chart (g : MvPolynomial σ K) (d e N : ℕ) (a b : σ)
    (hg : g.IsHomogeneous d) (hN : e*d+1 ≤ N) :
    frac a N (padded g d e N a b) (padded_homogeneous g d e N a b hg hN) =
      (frac a d g hg)^e * frac a 1 (X b) (isHomogeneous_X K b) := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_mul,HomogeneousLocalization.val_pow,frac_val,frac_val,frac_val]
  simp only [padded,map_mul,map_pow,pow_one]
  let M := algebraMap (MvPolynomial σ K) (Loc (K:=K) a)
  let u := invAxis (K:=K) a
  let k := N-(e*d+1)
  change M g^e * (M (X a))^k * M (X b) * u^N =
    (M g*u^d)^e * (M (X b)*u)
  have hu : M (X a)*u = 1 := IsLocalization.Away.mul_invSelf (X a : MvPolynomial σ K)
  have hk : k+d*e+1 = N := by dsimp [k]; rw [Nat.mul_comm d e]; omega
  have hU : u^N = u^k*(u^d)^e*u := by
    rw [← pow_mul,← pow_add,← pow_succ,hk]
  have hC : (M (X a))^k * u^k = 1 := by rw [← mul_pow,hu,one_pow]
  rw [hU]
  calc
    _ = ((M (X a))^k * u^k)*((M g*u^d)^e * (M (X b)*u)) := by ring
    _ = _ := by rw [hC,one_mul]

theorem homogeneous_scaled_eval {σ K L : Type*} [CommRing K] [CommRing L]
    (p : MvPolynomial σ K) (d : ℕ) (hp : p.IsHomogeneous d)
    (f : K →+* L) (z : σ → L) (u : L) :
    MvPolynomial.eval₂Hom f (fun i => u*z i) p = u^d * MvPolynomial.eval₂Hom f z p := by
  classical
  rw [← p.support_sum_monomial_coeff]
  simp only [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [MvPolynomial.eval₂Hom_monomial,Finsupp.prod,mul_pow,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hs]
  ring

end GSTNativeProjectiveJetPadding
