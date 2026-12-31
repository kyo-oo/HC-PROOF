import GSTNativeDetectorBarrier
import GSTNativeSharedSeamRead

/-! Exact transport of the true detector complement+boundary obstruction
under actual continuous navigation. No label-level support transport
is admitted. Invertible physical motion preserves nonavoidance. -/
noncomputable section
namespace GSTNativeActualBarrierTransport
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeRelativeDetectorDecomposition GSTNativeDetectorBarrier
open GSTNativeFiniteChainCalibration GSTNativeFixedActualSeamRead GSTNativeSharedSeamRead

def complementInclusion (X:TopCat) (W:Set X) : TopCat.of ↥Wᶜ ⟶ X :=
  TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩

def complementNav {X Y:TopCat} (f:X⟶Y) (W:Set X) (T:Set Y)
    (h:∀ x:X, x∉W → f x∉T) : TopCat.of ↥Wᶜ ⟶ TopCat.of ↥Tᶜ :=
  TopCat.ofHom ⟨fun x => ⟨f x.val,h x.val x.property⟩,
    Continuous.subtype_mk (f.hom.continuous.comp continuous_subtype_val) _⟩

theorem complement_nav_comm {X Y:TopCat} (f:X⟶Y) (W:Set X) (T:Set Y)
    (h:∀ x:X, x∉W → f x∉T) :
    complementInclusion X W ≫ f = complementNav f W T h ≫ complementInclusion Y T := by
  rfl

theorem complement_push {X Y:TopCat} (f:X⟶Y) (W:Set X) (T:Set Y)
    (h:∀ x:X, x∉W → f x∉T) (n:ℕ)
    (c:(singularChainsOf (TopCat.of ↥Wᶜ)).X n) :
    push f n (complementChain X W n c) =
      complementChain Y T n (push (complementNav f W T h) n c) := by
  change push f n (push (complementInclusion X W) n c) =
    push (complementInclusion Y T) n (push (complementNav f W T h) n c)
  rw [←push_comp,complement_nav_comm f W T h,push_comp]

theorem obstruction_maps {X Y:TopCat} (f:X⟶Y) (W:Set X) (T:Set Y)
    (h:∀ x:X, x∉W → f x∉T) (n:ℕ) :
    obstructionSpace X W n ≤ (obstructionSpace Y T n).comap (push f n).hom := by
  apply sup_le
  · rintro c ⟨a,rfl⟩
    change push f n (complementChain X W n a) ∈ obstructionSpace Y T n
    rw [complement_push f W T h]
    exact Submodule.mem_sup_left ⟨push (complementNav f W T h) n a,rfl⟩
  · rintro c ⟨b,rfl⟩
    change push f n ((singularChainsOf X).d (n+1) n b) ∈ obstructionSpace Y T n
    rw [push_boundary]
    exact Submodule.mem_sup_right ⟨push f (n+1) b,rfl⟩

theorem push_id (X:TopCat) (n:ℕ) (c:(singularChainsOf X).X n) :
    push (𝟙 X) n c=c := by simp [push]; rfl

theorem obstruction_transport_iff {X Y:TopCat} (f:X⟶Y) (g:Y⟶X)
    (W:Set X) (T:Set Y) (h:∀ x:X, x∉W → f x∉T)
    (hg:∀ y:Y,y∉T → g y∉W) (hfg:f≫g=𝟙 X) (n:ℕ)
    (c:(singularChainsOf X).X n) :
    push f n c ∈ obstructionSpace Y T n ↔ c ∈ obstructionSpace X W n := by
  constructor
  · intro hc
    have he := obstruction_maps g T W hg n hc
    change push g n (push f n c) ∈ obstructionSpace X W n at he
    rwa [←push_comp,hfg,push_id] at he
  · intro hc
    exact obstruction_maps f W T h n hc

theorem pull_supported {X Y:TopCat} (f:X⟶Y) (W:Set X) (T:Set Y)
    (h:∀ x:X,x∉W → f x∉T) (n:ℕ) (φ:cocycles Y n)
    (hφ:∀ c,cochainRead Y n φ (complementChain Y T n c)=0) :
    ∀ c,cochainRead X n (pullCocycle f n φ) (complementChain X W n c)=0 := by
  intro c
  rw [pull_read,complement_push f W T h]
  exact hφ _

#print axioms obstruction_maps
#print axioms obstruction_transport_iff
#print axioms pull_supported
end GSTNativeActualBarrierTransport
