import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Abel

namespace GSTNativeGlobalNavigationCocycle

variable {V E G : Type*} [AddCommGroup G]
variable (l r : E → V) (g : E → G)

/-- GST navigation, including reversed seams and arbitrary finite concatenation. -/
inductive Walk : V → V → G → Prop
  | nil (x : V) : Walk x x 0
  | fwd (e : E) : Walk (l e) (r e) (g e)
  | rev (e : E) : Walk (r e) (l e) (-g e)
  | join {x y z : V} {a b : G} :
      Walk x y a → Walk y z b → Walk x z (a+b)

theorem reversal {x y : V} {a : G} (h : Walk l r g x y a) :
    Walk l r g y x (-a) := by
  induction h with
  | nil x => simpa using Walk.nil (l := l) (r := r) (g := g) x
  | fwd e => exact Walk.rev e
  | rev e => simpa using Walk.fwd (l := l) (r := r) (g := g) e
  | join h₁ h₂ ih₁ ih₂ =>
    convert Walk.join ih₂ ih₁ using 1 <;> abel

/-- Root-path coordinates (e.g. those provided by a spanning tree). -/
def residual (b : V → G) (e : E) : G := b (l e) + g e - b (r e)

theorem residual_is_loop (root : V) (b : V → G)
    (hb : ∀ v, Walk l r g root v (b v)) (e : E) :
    Walk l r g root root (residual l r g b e) := by
  unfold residual
  rw [sub_eq_add_neg]
  exact Walk.join (Walk.join (hb (l e)) (Walk.fwd e))
    (reversal l r g (hb (r e)))

/-- Any subgroup absorbing residual seams absorbs every closed navigation.
This is the sufficient direction of exact monodromy generation. -/
theorem walk_residual_mem (b : V → G) (H : AddSubgroup G)
    (he : ∀ e, residual l r g b e ∈ H)
    {x y : V} {a : G} (h : Walk l r g x y a) :
    b x + a - b y ∈ H := by
  induction h with
  | nil x => simpa using H.zero_mem
  | fwd e => exact he e
  | rev e =>
    have hh := H.neg_mem (he e)
    convert hh using 1 <;> unfold residual <;> abel
  | @join x y z a c h₁ h₂ ih₁ ih₂ =>
    convert H.add_mem ih₁ ih₂ using 1 <;> abel

theorem loop_mem_iff_residual_mem (root : V) (b : V → G)
    (hb : ∀ v, Walk l r g root v (b v)) (H : AddSubgroup G) :
    (∀ a, Walk l r g root root a → a ∈ H) ↔
      (∀ e, residual l r g b e ∈ H) := by
  constructor
  · intro h e
    exact h _ (residual_is_loop l r g root b hb e)
  · intro h a ha
    have hh := walk_residual_mem l r g b H h ha
    convert hh using 1 <;> abel

/-- In a connected navigation graph, the root walk labels determine a
global potential if and only if ALL closed navigation shifts vanish. -/
theorem potential_iff_loop_zero (root : V) (b : V → G)
    (hb : ∀ v, Walk l r g root v (b v)) :
    (∃ p : V → G, ∀ e, g e = p (r e) - p (l e)) ↔
      (∀ a, Walk l r g root root a → a = 0) := by
  constructor
  · rintro ⟨p,hp⟩ a ha
    have hh : ∀ e, residual l r g p e ∈ (⊥ : AddSubgroup G) := by
      intro e
      rw [AddSubgroup.mem_bot]
      unfold residual
      rw [hp e]
      abel
    have hz := walk_residual_mem l r g p ⊥ hh ha
    rw [AddSubgroup.mem_bot] at hz
    calc
      a = p root + a - p root := by abel
      _ = 0 := hz
  · intro hz
    refine ⟨b, fun e => ?_⟩
    have he := hz _ (residual_is_loop l r g root b hb e)
    unfold residual at he
    calc
      g e = (b (l e) + g e - b (r e)) + (b (r e) - b (l e)) := by abel
      _ = b (r e) - b (l e) := by rw [he, zero_add]

/-- Rational bank transport is covariant along every seam navigation. -/
theorem bank_walk (bank : V → G → ℚ)
    (he : ∀ e j, bank (r e) (j + g e) = bank (l e) j)
    {x y : V} {a : G} (h : Walk l r g x y a) (j : G) :
    bank y (j+a) = bank x j := by
  induction h generalizing j with
  | nil x => simp
  | fwd e => exact he e j
  | rev e =>
    have hh := (he e (j + -g e)).symm
    convert hh using 1 <;> congr 1 <;> abel
  | @join x y z a b h₁ h₂ ih₁ ih₂ =>
    rw [← add_assoc, ih₂, ih₁]

/-- The residual seam subgroup is exactly the monodromy subgroup. -/
theorem residual_closure_eq_loop_closure (root : V) (b : V → G)
    (hb : ∀ v, Walk l r g root v (b v)) :
    AddSubgroup.closure (Set.range (residual l r g b)) =
    AddSubgroup.closure {a | Walk l r g root root a} := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨e,rfl⟩
    exact AddSubgroup.subset_closure (residual_is_loop l r g root b hb e)
  · apply (AddSubgroup.closure_le _).mpr
    intro a ha
    apply (loop_mem_iff_residual_mem l r g root b hb _).mpr
    · intro e
      exact AddSubgroup.subset_closure (Set.mem_range_self e)
    · exact ha

/-- Closed-loop labels already form a subgroup; every element of the
residual subgroup is realized by a finite actual navigation loop. -/
theorem loop_iff_mem_residual_closure (root : V) (b : V → G)
    (hb : ∀ v, Walk l r g root v (b v)) (a : G) :
    Walk l r g root root a ↔
      a ∈ AddSubgroup.closure (Set.range (residual l r g b)) := by
  constructor
  · intro ha
    exact (loop_mem_iff_residual_mem l r g root b hb _).mpr
      (fun e => AddSubgroup.subset_closure (Set.mem_range_self e)) a ha
  · intro ha
    let L : AddSubgroup G :=
      { carrier := {a | Walk l r g root root a}
        zero_mem' := Walk.nil root
        add_mem' := fun h₁ h₂ => Walk.join h₁ h₂
        neg_mem' := fun h => reversal l r g h }
    have hL : AddSubgroup.closure (Set.range (residual l r g b)) ≤ L := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨e,rfl⟩
      exact residual_is_loop l r g root b hb e
    exact hL ha

/-- Every bank on genuine seams is constant on each orbit of the global
navigation monodromy subgroup. In the cyclic cover set G = ZMod m. -/
theorem bank_residual_orbit (root : V) (b : V → G)
    (hb : ∀ v, Walk l r g root v (b v)) (bank : V → G → ℚ)
    (he : ∀ e j, bank (r e) (j + g e) = bank (l e) j)
    {a : G} (ha : a ∈ AddSubgroup.closure (Set.range (residual l r g b)))
    (j : G) : bank root (j+a) = bank root j := by
  let H : AddSubgroup G :=
    { carrier := {a | ∀ j, bank root (j+a) = bank root j}
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb j
        rw [← add_assoc, hb, ha]
      neg_mem' := by
        intro a ha j
        have hh := (ha (j + -a)).symm
        convert hh using 1 <;> congr 1 <;> abel }
  have hH : AddSubgroup.closure (Set.range (residual l r g b)) ≤ H := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨e,rfl⟩ j
    exact bank_walk l r g bank he (residual_is_loop l r g root b hb e) j
  exact hH ha j

#print axioms potential_iff_loop_zero
#print axioms residual_closure_eq_loop_closure
#print axioms bank_residual_orbit
#print axioms loop_iff_mem_residual_closure

end GSTNativeGlobalNavigationCocycle
