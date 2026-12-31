import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Field.Rat

/-! Filtered genuine chain comparison by successive relative cone fills.
All relative filling steps have to be proved from actual block geometry.
No duality or source surjectivity is used to prove the criterion. -/
namespace GSTNativeFilteredConeComparison
noncomputable section
variable {X0 X1 X2 Y0 Y1 Y2 : Type*}
  [AddCommGroup X0] [Module ℚ X0] [AddCommGroup X1] [Module ℚ X1]
  [AddCommGroup X2] [Module ℚ X2]
  [AddCommGroup Y0] [Module ℚ Y0] [AddCommGroup Y1] [Module ℚ Y1]
  [AddCommGroup Y2] [Module ℚ Y2]

def coneMap (dy : Y1 →ₗ[ℚ] Y0) (f : X1 →ₗ[ℚ] Y0)
    (dx : X1 →ₗ[ℚ] X0) : (Y1 × X1) →ₗ[ℚ] (Y0 × X0) :=
  ((dy.comp (LinearMap.fst ℚ Y1 X1)) +
    (f.comp (LinearMap.snd ℚ Y1 X1))).prod
      (-(dx.comp (LinearMap.snd ℚ Y1 X1)))

theorem coneMap_apply (dy : Y1 →ₗ[ℚ] Y0) (f : X1 →ₗ[ℚ] Y0)
    (dx : X1 →ₗ[ℚ] X0) (y : Y1) (x : X1) :
    coneMap dy f dx (y,x) = (dy y + f x, -dx x) := rfl

theorem cone_sq_zero
    (dy':Y2→ₗ[ℚ]Y1) (dy:Y1→ₗ[ℚ]Y0)
    (dx':X2→ₗ[ℚ]X1) (dx:X1→ₗ[ℚ]X0)
    (f':X2→ₗ[ℚ]Y1) (f:X1→ₗ[ℚ]Y0)
    (hy:dy.comp dy'=0) (hx:dx.comp dx'=0)
    (hf:dy.comp f'=f.comp dx') :
    (coneMap dy f dx).comp (coneMap dy' f' dx')=0 := by
  apply LinearMap.ext
  rintro ⟨y,x⟩
  change coneMap dy f dx (coneMap dy' f' dx' (y,x)) = 0
  rw [coneMap_apply,coneMap_apply,map_add,map_neg,map_neg]
  have h1 : dy (dy' y)=0 := LinearMap.congr_fun hy y
  have h2 : dx (dx' x)=0 := LinearMap.congr_fun hx x
  have h3 : dy (f' x)=f (dx' x) := LinearMap.congr_fun hf x
  rw [h1,h2,h3,zero_add,add_neg_cancel,neg_neg]
  rfl

/-- An acyclic associated graded pays actual exactness by finite elimination.
Relative exactness is stated concretely: a genuine cycle in the current
filtration is homologous there to a lower-filtration chain. -/
theorem filtered_exact
    {B C D : Type*} [AddCommGroup B] [Module ℚ B]
    [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]
    (b:B→ₗ[ℚ]C) (d:C→ₗ[ℚ]D)
    (U:ℕ→Submodule ℚ C) (V:ℕ→Submodule ℚ B)
    (hV:Monotone V) (hzero:U 0=⊥) (hdb:d.comp b=0)
    (hstep:∀ r x, x∈U (r+1) → d x=0 →
      ∃ y∈V (r+1), x-b y∈U r) :
    ∀ r x, x∈U r → d x=0 → ∃ y∈V r, b y=x := by
  intro r
  induction r with
  | zero =>
    intro x hx _
    have hx0 : x=0 := by simpa [hzero] using hx
    exact ⟨0,zero_mem _,by simp [hx0]⟩
  | succ r ih =>
    intro x hx hd
    obtain ⟨y,hy,hxy⟩:=hstep r x hx hd
    have hd' : d (x-b y)=0 := by
      rw [map_sub,hd,show d (b y)=0 from LinearMap.congr_fun hdb y,sub_zero]
    obtain ⟨z,hz,hbz⟩:=ih (x-b y) hxy hd'
    refine ⟨y+z,(V (r+1)).add_mem hy (hV (Nat.le_succ r) hz),?_⟩
    rw [map_add,hbz]
    abel

theorem filtered_global_exact
    {B C D : Type*} [AddCommGroup B] [Module ℚ B]
    [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]
    (b:B→ₗ[ℚ]C) (d:C→ₗ[ℚ]D)
    (U:ℕ→Submodule ℚ C) (V:ℕ→Submodule ℚ B) (N:ℕ)
    (hV:Monotone V) (hzero:U 0=⊥) (htop:U N=⊤)
    (hdb:d.comp b=0)
    (hstep:∀ r x, x∈U (r+1) → d x=0 →
      ∃ y∈V (r+1), x-b y∈U r) :
    ∀ x, d x=0 → ∃ y, b y=x := by
  intro x hx
  obtain ⟨y,_,hy⟩:=filtered_exact b d U V hV hzero hdb hstep N x (by rw [htop]; trivial) hx
  exact ⟨y,hy⟩

/-- Exactness at the actual middle cone implies surjection on cycle classes. -/
theorem cone_surjective_cycles
    {A B C D E F G : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    [AddCommGroup D] [Module ℚ D] [AddCommGroup E] [Module ℚ E]
    [AddCommGroup F] [Module ℚ F] [AddCommGroup G] [Module ℚ G]
    (dx:A→ₗ[ℚ]B) (dx0:B→ₗ[ℚ]G) (dy:C→ₗ[ℚ]D) (dy':E→ₗ[ℚ]C)
    (f:A→ₗ[ℚ]C) (f0:B→ₗ[ℚ]D)
    (hex:∀ u:C×B, coneMap dy f0 dx0 u=0 →
      ∃ v:E×A, coneMap dy' f dx v=u) :
    ∀ y:C, dy y=0 → ∃ x:A, dx x=0 ∧ ∃ w:E, y-f x=dy' w := by
  intro y hy
  obtain ⟨⟨w,x⟩,he⟩:=hex (y,0) (by rw [coneMap_apply,hy,map_zero,map_zero,zero_add,neg_zero]; rfl)
  rw [coneMap_apply] at he
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  change dy' w+f x=y at h1
  change -dx x=0 at h2
  refine ⟨x,neg_eq_zero.mp h2,w,?_⟩
  rw [←h1]
  abel

/-- Exactness at the next actual cone implies injection on cycle classes. -/
theorem cone_injective_cycles
    {A B C D E F : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    [AddCommGroup D] [Module ℚ D] [AddCommGroup E] [Module ℚ E]
    [AddCommGroup F] [Module ℚ F]
    (dx:A→ₗ[ℚ]B) (dx':F→ₗ[ℚ]A)
    (dy:C→ₗ[ℚ]D) (dy':E→ₗ[ℚ]C)
    (f:A→ₗ[ℚ]D) (f':F→ₗ[ℚ]C)
    (hex:∀ u:C×A, coneMap dy f dx u=0 →
      ∃ v:E×F, coneMap dy' f' dx' v=u) :
    ∀ x:A, dx x=0 → (∃ y:C, dy y=f x) → ∃ z:F, dx' z=x := by
  intro x hx hfy
  obtain ⟨y,hy⟩:=hfy
  obtain ⟨⟨w,z⟩,he⟩:=hex (-y,x) (by rw [coneMap_apply,map_neg,hy,hx,neg_zero,neg_add_cancel]; rfl)
  rw [coneMap_apply] at he
  have hh := congrArg Prod.snd he
  change -dx' z=x at hh
  exact ⟨-z,by rw [map_neg,hh]⟩

#print axioms cone_sq_zero
#print axioms filtered_exact
#print axioms filtered_global_exact
#print axioms cone_surjective_cycles
#print axioms cone_injective_cycles

section QuotientComparison
variable {A B C D E F : Type*}
    [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]
    [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]

/-- Boundaries as actual chains in the kernel of the outgoing differential. -/
def boundaries (b : E→ₗ[ℚ]A) (d : A→ₗ[ℚ]B)
    (h : d.comp b=0) : Submodule ℚ (LinearMap.ker d) :=
  LinearMap.range (b.codRestrict (LinearMap.ker d) (fun e=>LinearMap.congr_fun h e))

theorem boundaries_iff (b:E→ₗ[ℚ]A) (d:A→ₗ[ℚ]B)
    (h:d.comp b=0) (z:LinearMap.ker d) :
    z∈boundaries b d h ↔ ∃ e:E,b e=z.val := by
  constructor
  · rintro ⟨e,he⟩
    exact ⟨e,congrArg Subtype.val he⟩
  · rintro ⟨e,he⟩
    exact ⟨e,Subtype.ext he⟩

def cycleMap (dx:A→ₗ[ℚ]B) (dy:C→ₗ[ℚ]D) (f:A→ₗ[ℚ]C) (f0:B→ₗ[ℚ]D)
    (hcomm:dy.comp f=f0.comp dx) : LinearMap.ker dx→ₗ[ℚ]LinearMap.ker dy :=
  (f.comp (LinearMap.ker dx).subtype).codRestrict (LinearMap.ker dy) (fun x=>by
    change dy (f x.val)=0
    have h:=LinearMap.congr_fun hcomm x.val
    change dy (f x.val)=f0 (dx x.val) at h
    rw [h,show dx x.val=0 from x.property,map_zero])

def classMap
    (bx:E→ₗ[ℚ]A) (dx:A→ₗ[ℚ]B) (by':F→ₗ[ℚ]C) (dy:C→ₗ[ℚ]D)
    (hx:dx.comp bx=0) (hy:dy.comp by'=0)
    (f:A→ₗ[ℚ]C) (f0:B→ₗ[ℚ]D) (f1:E→ₗ[ℚ]F)
    (hcomm:dy.comp f=f0.comp dx) (hbcomm:f.comp bx=by'.comp f1) :
    (LinearMap.ker dx ⧸ boundaries bx dx hx)→ₗ[ℚ]
      (LinearMap.ker dy ⧸ boundaries by' dy hy) :=
  (boundaries bx dx hx).liftQ ((boundaries by' dy hy).mkQ.comp (cycleMap dx dy f f0 hcomm)) (by
    intro z hz
    obtain ⟨e,he⟩:=(boundaries_iff bx dx hx z).mp hz
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    apply (boundaries_iff by' dy hy _).mpr
    refine ⟨f1 e,?_⟩
    change by' (f1 e)=f z.val
    rw [←he]
    exact (LinearMap.congr_fun hbcomm e).symm)

/-- The quotient equivalence from the two cycle-class criteria produced by
adjacent cone exactness. The map is the actual classMap of the given
chain map, and not an arbitrary vector-space isomorphism. -/
def classEquiv
    (bx:E→ₗ[ℚ]A) (dx:A→ₗ[ℚ]B) (by':F→ₗ[ℚ]C) (dy:C→ₗ[ℚ]D)
    (hx:dx.comp bx=0) (hy:dy.comp by'=0)
    (f:A→ₗ[ℚ]C) (f0:B→ₗ[ℚ]D) (f1:E→ₗ[ℚ]F)
    (hcomm:dy.comp f=f0.comp dx) (hbcomm:f.comp bx=by'.comp f1)
    (hsurj:∀ y:C, dy y=0 → ∃ x:A, dx x=0 ∧ ∃ w:F, y-f x=by' w)
    (hinj:∀ x:A, dx x=0 → (∃ w:F, by' w=f x) → ∃ e:E, bx e=x) :
    (LinearMap.ker dx ⧸ boundaries bx dx hx) ≃ₗ[ℚ]
      (LinearMap.ker dy ⧸ boundaries by' dy hy) := by
  let g:=classMap bx dx by' dy hx hy f f0 f1 hcomm hbcomm
  refine LinearEquiv.ofBijective g ⟨?_,?_⟩
  · apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro q hq
    obtain ⟨z,rfl⟩:=(boundaries bx dx hx).mkQ_surjective q
    have hg:g ((boundaries bx dx hx).mkQ z)=0:=hq
    change (boundaries by' dy hy).mkQ (cycleMap dx dy f f0 hcomm z)=0 at hg
    have hmem:cycleMap dx dy f f0 hcomm z∈boundaries by' dy hy :=
      (Submodule.Quotient.mk_eq_zero _).mp hg
    obtain ⟨e,he⟩:=(boundaries_iff by' dy hy _).mp hmem
    have hfx:by' e=f z.val:=he
    obtain ⟨w,hw⟩:=hinj z.val z.property ⟨e,hfx⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((boundaries_iff bx dx hx z).mpr ⟨w,hw⟩)
  · intro q
    obtain ⟨y,rfl⟩:=(boundaries by' dy hy).mkQ_surjective q
    obtain ⟨x,hx',w,hw⟩:=hsurj y.val y.property
    let z:LinearMap.ker dx:=⟨x,hx'⟩
    refine ⟨(boundaries bx dx hx).mkQ z,?_⟩
    change (boundaries by' dy hy).mkQ (cycleMap dx dy f f0 hcomm z)=
      (boundaries by' dy hy).mkQ y
    apply (Submodule.Quotient.eq _).mpr
    apply (boundaries_iff by' dy hy _).mpr
    refine ⟨-w,?_⟩
    change by' (-w)= f x-y.val
    rw [map_neg,←hw,neg_sub]

#print axioms classEquiv
end QuotientComparison
end
end GSTNativeFilteredConeComparison
