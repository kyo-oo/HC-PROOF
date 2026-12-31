import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic
noncomputable section
namespace GSTNativeScaledHomogeneousMap
open HomogeneousLocalization
section General
variable {A B σ τ : Type*} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
variable {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
variable (N : ℕ) (f : A →+* B) (hdeg : ∀ {d : ℕ} {a : A}, a ∈ 𝒜 d → f a ∈ ℬ (N*d))
variable {P : Submonoid A} {Q : Submonoid B} (hpq : P ≤ Q.comap f)

def scaledFraction (c : NumDenSameDeg 𝒜 P) : NumDenSameDeg ℬ Q :=
  ⟨N*c.deg,⟨f c.num,hdeg c.num.2⟩,⟨f c.den,hdeg c.den.2⟩,hpq c.den_mem⟩

set_option backward.isDefEq.respectTransparency.types false in
def scaledMapFun : HomogeneousLocalization 𝒜 P → HomogeneousLocalization ℬ Q :=
  Quotient.map' (scaledFraction N f hdeg hpq) (by
    intro x y e
    change x.embedding = y.embedding at e
    change (scaledFraction N f hdeg hpq x).embedding = (scaledFraction N f hdeg hpq y).embedding
    apply_fun IsLocalization.map (Localization Q) f hpq at e
    simp_rw [NumDenSameDeg.embedding, Localization.mk_eq_mk', IsLocalization.map_mk', ← Localization.mk_eq_mk'] at e
    exact e)

@[simp] theorem scaledMapFun_mk (c : NumDenSameDeg 𝒜 P) :
    scaledMapFun N f hdeg hpq (HomogeneousLocalization.mk c) =
      HomogeneousLocalization.mk (scaledFraction N f hdeg hpq c) := rfl

theorem val_scaledMapFun (z : HomogeneousLocalization 𝒜 P) :
    (scaledMapFun N f hdeg hpq z).val = IsLocalization.map (Localization Q) f hpq z.val := by
  obtain ⟨c,rfl⟩ := HomogeneousLocalization.mk_surjective z
  simp only [scaledMapFun_mk,HomogeneousLocalization.val_mk]
  simp_rw [Localization.mk_eq_mk', IsLocalization.map_mk', ← Localization.mk_eq_mk']
  rfl

def scaledMap : HomogeneousLocalization 𝒜 P →+* HomogeneousLocalization ℬ Q where
  toFun := scaledMapFun N f hdeg hpq
  map_zero' := by apply HomogeneousLocalization.val_injective _; simp [val_scaledMapFun]
  map_one' := by apply HomogeneousLocalization.val_injective _; simp [val_scaledMapFun]
  map_add' x y := by
    apply HomogeneousLocalization.val_injective _
    simp only [val_scaledMapFun, HomogeneousLocalization.val_add,map_add]
  map_mul' x y := by
    apply HomogeneousLocalization.val_injective _
    simp only [val_scaledMapFun, HomogeneousLocalization.val_mul,map_mul]

theorem val_scaledMap (z : HomogeneousLocalization 𝒜 P) :
    (scaledMap N f hdeg hpq z).val = IsLocalization.map (Localization Q) f hpq z.val :=
  val_scaledMapFun N f hdeg hpq z

def scaledAway (a : A) : Away 𝒜 a →+* Away ℬ (f a) :=
  scaledMap N f hdeg (by rintro _ ⟨r,rfl⟩; exact ⟨r,by simp⟩)

@[simp] theorem scaledAway_mk {a : A} {d : ℕ} (ha : a ∈ 𝒜 d) (n : ℕ)
    (x : A) (hx : x ∈ 𝒜 (n • d)) :
    scaledAway N f hdeg a (Away.mk 𝒜 ha n x hx) =
      Away.mk ℬ (hdeg ha) n (f x) (by
        convert hdeg hx using 1 <;> simp [nsmul_eq_mul] <;> ring) := by
  apply HomogeneousLocalization.val_injective _
  unfold scaledAway
  rw [val_scaledMap]
  simp only [Away.val_mk,Localization.mk_eq_mk',IsLocalization.map_mk']
  simp [map_pow]

theorem scaledAway_transition {a b : A} {d e : ℕ} (ha : a ∈ 𝒜 d) (hb : b ∈ 𝒜 e) :
    (awayMap ℬ (hdeg hb) (map_mul f a b)).comp (scaledAway N f hdeg a) =
      (scaledAway N f hdeg (a*b)).comp (awayMap 𝒜 hb rfl) := by
  ext z
  obtain ⟨n,x,hx,rfl⟩ := Away.mk_surjective 𝒜 ha z
  simp only [RingHom.comp_apply,scaledAway_mk,awayMap_mk]
  simp [Away.val_mk,map_mul,map_pow]
end General
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K σ τ : Type*} [CommRing K]

def substitution (F : σ → MvPolynomial τ K) : MvPolynomial σ K →+* MvPolynomial τ K := eval₂Hom C F

theorem substitution_scaled (N : ℕ) (F : σ → MvPolynomial τ K)
    (hF : ∀ i,(F i).IsHomogeneous N) {d : ℕ} {x : MvPolynomial σ K}
    (hx : x.IsHomogeneous d) : (substitution F x).IsHomogeneous (N*d) :=
  hx.eval₂ C F (fun k => isHomogeneous_C _ k) hF
#print axioms scaledMap
#print axioms scaledAway_transition
#print axioms substitution_scaled
end GSTNativeScaledHomogeneousMap
