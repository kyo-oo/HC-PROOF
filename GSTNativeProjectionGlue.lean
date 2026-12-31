import GSTNativeScaledHomogeneousMap
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomogeneousLocalization
noncomputable section
namespace GSTNativeProjectionGlue
universe u
variable {A B : Type u} {σ τ : Type*} [CommRing A] [CommRing B]
 [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
variable {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
variable (N:ℕ) (ψ:A→+*B) (hdeg:∀ {d:ℕ} {a:A},a∈𝒜 d → ψ a∈ℬ (N*d))
open GSTNativeScaledHomogeneousMap
abbrev V (a:A) := Proj.basicOpen ℬ (ψ a)

def localMap (a:A) {d:ℕ} (ha:a∈𝒜 d) (hd:0<d) :
  (V (ℬ:=ℬ) ψ a).toScheme ⟶ Proj 𝒜 :=
  Proj.basicOpenToSpec ℬ (ψ a) ≫ Spec.map (CommRingCat.ofHom (scaledAway N ψ hdeg a)) ≫
  Proj.awayι 𝒜 a ha hd

theorem local_transition {a b:A} {d e:ℕ} (ha:a∈𝒜 d) (hb:b∈𝒜 e) (hd:0<d) :
  (Proj ℬ).homOfLE (Proj.basicOpen_mono ℬ (ψ a) (ψ (a*b)) ⟨ψ b,map_mul ψ a b⟩) ≫ localMap N ψ hdeg a ha hd =
  localMap N ψ hdeg (a*b) (SetLike.mul_mem_graded ha hb) (hd.trans_le (Nat.le_add_right d e)) := by
  unfold localMap
  rw [← Proj.basicOpenToSpec_SpecMap_awayMap_assoc ℬ (hdeg hb) (map_mul ψ a b)]
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, scaledAway_transition N ψ hdeg ha hb, CommRingCat.ofHom_comp, Spec.map_comp]
  simp only [Category.assoc, Proj.SpecMap_awayMap_awayι]

theorem chart_fac {a : A} {d : ℕ} (ha : a∈𝒜 d) (hd:0<d) :
    Proj.basicOpenToSpec 𝒜 a ≫ Proj.awayι 𝒜 a ha hd = (Proj.basicOpen 𝒜 a).ι := by
  rw [← Proj.basicOpenIsoSpec_hom 𝒜 a ha hd, Proj.awayι, Iso.hom_inv_id_assoc]

theorem localMap_independent (a:A) {d e:ℕ}
    (ha:a∈𝒜 d) (hb:a∈𝒜 e) (hd:0<d) (he:0<e) :
    localMap N ψ hdeg a ha hd = localMap N ψ hdeg a hb he := by
  have hι : Proj.awayι 𝒜 a ha hd = Proj.awayι 𝒜 a hb he := by
    letI : IsIso (Proj.basicOpenToSpec 𝒜 a) := by
      rw [← Proj.basicOpenIsoSpec_hom 𝒜 a ha hd]
      infer_instance
    apply (cancel_epi (Proj.basicOpenToSpec 𝒜 a)).mp
    exact (chart_fac ha hd).trans (chart_fac hb he).symm
  unfold localMap
  rw [hι]

theorem local_transition_eq {a b c:A} {d e q:ℕ} (ha:a∈𝒜 d) (hb:b∈𝒜 e) (hd:0<d)
    (hc:c=a*b) (hq:c∈𝒜 q) (hqp:0<q) :
    (Proj ℬ).homOfLE (Proj.basicOpen_mono ℬ (ψ a) (ψ c)
      ⟨ψ b,by rw [hc,map_mul]⟩) ≫ localMap N ψ hdeg a ha hd =
      localMap N ψ hdeg c hq hqp := by
  subst c
  rw [local_transition N ψ hdeg ha hb hd]
  exact localMap_independent N ψ hdeg _ _ _ _ _

theorem scaledElem_pow {a b:A} {d e:ℕ} (ha:a∈𝒜 d) (hb:b∈𝒜 e) :
    (scaledAway N ψ hdeg a (Away.isLocalizationElem ha hb)) ^ N =
      Away.isLocalizationElem (hdeg ha) (hdeg hb) := by
  simp only [Away.isLocalizationElem,scaledAway_mk]
  apply HomogeneousLocalization.val_injective _
  simp only [HomogeneousLocalization.val_pow,Away.val_mk,map_pow,Localization.mk_eq_mk',← IsLocalization.mk'_pow]
  simp [← pow_mul, Nat.mul_comm N]

theorem local_preimage {a b:A} {d e:ℕ} (ha:a∈𝒜 d) (hb:b∈𝒜 e) (hd:0<d) (he:0<e) (hN:0<N) :
    localMap N ψ hdeg a ha hd ⁻¹ᵁ Proj.basicOpen 𝒜 b =
      (V (ℬ:=ℬ) ψ a).ι ⁻¹ᵁ V ψ b := by
  unfold localMap
  rw [Scheme.Hom.comp_preimage,Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen (𝒜:=𝒜) ha hd hb he,SpecMap_preimage_basicOpen]
  change (Proj.basicOpenToSpec ℬ (ψ a)) ⁻¹ᵁ PrimeSpectrum.basicOpen
    (scaledAway N ψ hdeg a (Away.isLocalizationElem ha hb)) = _
  rw [← PrimeSpectrum.basicOpen_pow _ N hN, scaledElem_pow N ψ hdeg ha hb,
    ← Proj.awayι_preimage_basicOpen (𝒜:=ℬ) (hdeg ha) (Nat.mul_pos hN hd) (hdeg hb) (Nat.mul_pos hN he),
    ← Scheme.Hom.comp_preimage, chart_fac (hdeg ha) (Nat.mul_pos hN hd)]

variable {J : Type*} (a : J → A) (d : J → ℕ)
    (ha : ∀ i, a i ∈ 𝒜 (d i)) (hd : ∀ i,0<d i)

abbrev O := ⨆ i,V (ℬ:=ℬ) ψ (a i)

set_option backward.isDefEq.respectTransparency false in
def ambientProjection : (O (ℬ:=ℬ) ψ a).toScheme ⟶ Proj 𝒜 :=
  (Scheme.Opens.iSupOpenCover (fun i => V (ℬ:=ℬ) ψ (a i))).glueMorphisms
    (fun i => localMap N ψ hdeg (a i) (ha i) (hd i)) (by
      intro i j
      change J at i j
      let hpb := isPullback_opens_inf_le (le_iSup (fun i => V (ℬ:=ℬ) ψ (a i)) i)
        (le_iSup (fun i => V (ℬ:=ℬ) ψ (a i)) j)
      apply (cancel_epi hpb.isoPullback.hom).mp
      simp only [← Category.assoc]
      have hf : hpb.isoPullback.hom ≫ pullback.fst
          ((Scheme.Opens.iSupOpenCover (fun i => V (ℬ:=ℬ) ψ (a i))).f i)
          ((Scheme.Opens.iSupOpenCover (fun i => V (ℬ:=ℬ) ψ (a i))).f j) =
          (Proj ℬ).homOfLE inf_le_left := hpb.isoPullback_hom_fst
      have hs : hpb.isoPullback.hom ≫ pullback.snd
          ((Scheme.Opens.iSupOpenCover (fun i => V (ℬ:=ℬ) ψ (a i))).f i)
          ((Scheme.Opens.iSupOpenCover (fun i => V (ℬ:=ℬ) ψ (a i))).f j) =
          (Proj ℬ).homOfLE inf_le_right := hpb.isoPullback_hom_snd
      rw [hf,hs]
      have he : V (ℬ:=ℬ) ψ (a i*a j) = V ψ (a i) ⊓ V ψ (a j) := by
        simp [V,map_mul,Proj.basicOpen_mul]
      let k := ((Proj ℬ).isoOfEq he).hom
      apply (cancel_epi k).mp
      have hki : k ≫ (Proj ℬ).homOfLE (inf_le_left : V ψ (a i) ⊓ V ψ (a j) ≤ V ψ (a i)) =
        (Proj ℬ).homOfLE (Proj.basicOpen_mono ℬ (ψ (a i)) (ψ (a i*a j)) ⟨ψ (a j),map_mul ψ _ _⟩) := by
        rw [← cancel_mono (V (ℬ:=ℬ) ψ (a i)).ι]
        simp [k]
      have hkj : k ≫ (Proj ℬ).homOfLE (inf_le_right : V ψ (a i) ⊓ V ψ (a j) ≤ V ψ (a j)) =
        (Proj ℬ).homOfLE (Proj.basicOpen_mono ℬ (ψ (a j)) (ψ (a i*a j)) ⟨ψ (a i),by rw [mul_comm (ψ (a j)),← map_mul]⟩) := by
        rw [← cancel_mono (V (ℬ:=ℬ) ψ (a j)).ι]
        simp [k]
      rw [← Category.assoc,hki,← Category.assoc,hkj,local_transition N ψ hdeg (ha i) (ha j) (hd i)]
      exact (local_transition_eq N ψ hdeg (ha j) (ha i) (hd j) (mul_comm (a i) (a j)) (SetLike.mul_mem_graded (ha i) (ha j)) ((hd i).trans_le (Nat.le_add_right (d i) (d j)))).symm)

set_option backward.isDefEq.respectTransparency false in
theorem ambient_preimage (b:A) {e:ℕ} (hb:b∈𝒜 e) (he:0<e) (hN:0<N) :
    ambientProjection N ψ hdeg a d ha hd ⁻¹ᵁ Proj.basicOpen 𝒜 b =
    (O (ℬ:=ℬ) ψ a).ι ⁻¹ᵁ V ψ b := by
  ext x
  let C := Scheme.Opens.iSupOpenCover (fun i => V (ℬ:=ℬ) ψ (a i))
  obtain ⟨i,y,rfl⟩ := C.exists_eq x
  change J at i
  change y ∈ C.f i ⁻¹ᵁ (ambientProjection N ψ hdeg a d ha hd ⁻¹ᵁ Proj.basicOpen 𝒜 b) ↔
    y ∈ C.f i ⁻¹ᵁ ((O (ℬ:=ℬ) ψ a).ι ⁻¹ᵁ V ψ b)
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ambientProjection,
    Scheme.Cover.ι_glueMorphisms, local_preimage N ψ hdeg (ha i) hb (hd i) he hN]
  change _ ↔ y ∈ ((Proj ℬ).homOfLE (le_iSup (fun i => V (ℬ:=ℬ) ψ (a i)) i) ≫
    (O (ℬ:=ℬ) ψ a).ι) ⁻¹ᵁ V ψ b
  rw [Scheme.homOfLE_ι]

def projectionOnX {X : Scheme.{u}} (e:X⟶Proj ℬ)
    (hRange:Set.range e⊆Set.range (O (ℬ:=ℬ) ψ a).ι) : X ⟶ Proj 𝒜 :=
  IsOpenImmersion.lift (O (ℬ:=ℬ) ψ a).ι e hRange ≫ ambientProjection N ψ hdeg a d ha hd

theorem projectionOnX_preimage {X : Scheme.{u}} (e:X⟶Proj ℬ)
    (hRange:Set.range e⊆Set.range (O (ℬ:=ℬ) ψ a).ι)
    (b:A) {k:ℕ} (hb:b∈𝒜 k) (hk:0<k) (hN:0<N) :
    projectionOnX N ψ hdeg a d ha hd e hRange ⁻¹ᵁ Proj.basicOpen 𝒜 b =
    e ⁻¹ᵁ V (ℬ:=ℬ) ψ b := by
  rw [projectionOnX, Scheme.Hom.comp_preimage, ambient_preimage N ψ hdeg a d ha hd b hb hk hN,
    ← Scheme.Hom.comp_preimage, IsOpenImmersion.lift_fac]

/-- The actual induced map of degree-zero coefficient rings. -/
def zeroMap : 𝒜 0 →+* ℬ 0 where
  toFun x := ⟨ψ x,by simpa using hdeg x.2⟩
  map_one' := Subtype.ext (map_one ψ)
  map_mul' x y := by apply Subtype.ext; exact map_mul ψ (x:A) (y:A)
  map_zero' := Subtype.ext (map_zero ψ)
  map_add' x y := by apply Subtype.ext; exact map_add ψ (x:A) (y:A)

theorem scaledAway_zero (a:A) :
    (scaledAway N ψ hdeg a).comp (fromZeroRingHom 𝒜 (Submonoid.powers a)) =
    (fromZeroRingHom ℬ (Submonoid.powers (ψ a))).comp (zeroMap N ψ hdeg) := by
  apply RingHom.ext
  intro x
  apply HomogeneousLocalization.val_injective _
  change (scaledAway N ψ hdeg a (HomogeneousLocalization.mk
      ⟨0,x,1,one_mem _⟩)).val =
      (HomogeneousLocalization.mk ⟨0,zeroMap N ψ hdeg x,1,one_mem _⟩).val
  unfold scaledAway
  rw [val_scaledMap,HomogeneousLocalization.val_mk,HomogeneousLocalization.val_mk]
  simp_rw [Localization.mk_eq_mk',IsLocalization.map_mk']
  simp [zeroMap]

theorem local_base {a:A} {d:ℕ} (ha:a∈𝒜 d) (hd:0<d) (hN:0<N) :
    localMap N ψ hdeg a ha hd ≫ Proj.toSpecZero 𝒜 =
    (V (ℬ:=ℬ) ψ a).ι ≫ Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (zeroMap N ψ hdeg)) := by
  calc
    _ = Proj.basicOpenToSpec ℬ (ψ a) ≫
        Spec.map (CommRingCat.ofHom ((scaledAway N ψ hdeg a).comp (fromZeroRingHom 𝒜 (Submonoid.powers a)))) := by
      simp [localMap,Category.assoc,Proj.awayι_toSpecZero,← Spec.map_comp,CommRingCat.ofHom_comp]
    _ = Proj.basicOpenToSpec ℬ (ψ a) ≫
        Spec.map (CommRingCat.ofHom ((fromZeroRingHom ℬ (Submonoid.powers (ψ a))).comp (zeroMap N ψ hdeg))) := by rw [scaledAway_zero]
    _ = Proj.basicOpenToSpec ℬ (ψ a) ≫ Proj.awayι ℬ (ψ a) (hdeg ha) (Nat.mul_pos hN hd) ≫
        Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (zeroMap N ψ hdeg)) := by
      rw [Proj.awayι_toSpecZero_assoc,CommRingCat.ofHom_comp,Spec.map_comp]
    _ = _ := by rw [← Category.assoc,chart_fac (hdeg ha) (Nat.mul_pos hN hd)]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
theorem ambient_base (hN:0<N) :
    ambientProjection N ψ hdeg a d ha hd ≫ Proj.toSpecZero 𝒜 =
    (O (ℬ:=ℬ) ψ a).ι ≫ Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (zeroMap N ψ hdeg)) := by
  apply (Scheme.Opens.iSupOpenCover (fun i => V (ℬ:=ℬ) ψ (a i))).hom_ext
  intro i
  change J at i
  rw [ambientProjection, Scheme.Cover.ι_glueMorphisms_assoc, local_base N ψ hdeg (ha i) (hd i) hN]
  simp only [Scheme.Opens.iSupOpenCover, Scheme.homOfLE_ι_assoc]

set_option maxHeartbeats 2000000 in
theorem projectionOnX_base {X : Scheme.{u}} (e:X⟶Proj ℬ)
    (hRange:Set.range e⊆Set.range (O (ℬ:=ℬ) ψ a).ι) (hN:0<N) :
    projectionOnX N ψ hdeg a d ha hd e hRange ≫ Proj.toSpecZero 𝒜 =
    e ≫ Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (zeroMap N ψ hdeg)) := by
  rw [projectionOnX,Category.assoc,ambient_base N ψ hdeg a d ha hd hN,
    IsOpenImmersion.lift_fac_assoc]

#print axioms projectionOnX_base
#print axioms chart_fac
#print axioms scaledElem_pow
#print axioms local_preimage
#print axioms ambientProjection
#print axioms projectionOnX_preimage
#print axioms local_transition
end GSTNativeProjectionGlue
