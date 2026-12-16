import GSTOwnerBottSupportLanding
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# GST Frobenius-orbit amplification (Theorem E)

The Bockstein charge is Galois-equivariant (`delta ∘ Fr = Frδ ∘ delta`),
so the charge-free kernel is stable under the Frobenius action, and
Frobenius orbits of charge-free classes are recyclable: every iterate of
a charge-free modular class again carries an ACTUAL integral source.
This is the Frobenius-orbit amplification mechanism for the Universal
GST source-existence problem.

## The Frobenius datum (the named geometric inputs)

* `Fr : B →+ B` is the action of the actual Frobenius correspondence on
  the finite-coefficient read space `B = H^k_Z(X, F_ell)`.
* `Frδ : T →+ T` is the Galois action on the genuine torsion Bockstein
  charge group `T = H^{k+1}_Z(X, ℤ)[ell]`.
* `FrF : F →+ F` is the Galois action on the integral Hodge reads.
* The charge equivariance `hδ : ∀ b, delta (Fr b) = Frδ (delta b)` and
  the read equivariance `hr : ∀ b, r (Fr b) = FrF (r b)` are the named
  geometric inputs: the Bockstein operator of the coefficient sequence
  is defined over the integers, hence commutes with the Galois action.
  This module takes these laws as hypotheses and never asserts them.

## The amplification reading

One charge-free class `b` (a single recyclable direction) generates the
whole Frobenius orbit `frIter Fr n b`. Every orbit member is
charge-free (`kernel_stable`, `ker_stable`), hence has an actual
integral source by coefficient exactness (`orbit_sources`,
`orbit_source_family`), and even finite sums of orbit members are
recyclable (`orbit_sum_sources`): the orbit spans recyclable
directions. A torsion budget killing one charge kills the charge of
the whole orbit (`orbit_of_torsion_killed`), and the scaled orbit
members are actually sourced (`orbit_torsion_killed_sources`, combined
with `GSTOwnerBottSupportLanding.lift_after_torsion_kill`). The orbit
is Galois-stable by construction (`orbit_fr_stable`), and the read of
an orbit is the orbit of the read (`read_orbit`).

## Honest absoluteness note ([O-AbsK3])

The equivariance laws `hδ` and `hr` are NOT proved here. At a complex
chart of a K3-type model, the Frobenius correspondence and the
Bockstein operator must be identified on the actual cohomology of the
chart, and that identification must be absolute (independent of the
chosen complex model). This is the open condition [O-AbsK3]; the
present module isolates exactly the schematic laws that this geometric
input has to supply, and it makes no claim that [O-AbsK3] holds at
every K3 chart.

All layers are additive: no `Module ℚ` structure appears anywhere. The
read space keeps its finite-coefficient character and the charge space
its genuine torsion character (the coefficient-layer doctrine).
-/

noncomputable section
open scoped BigOperators
namespace GSTFrobeniusOrbitAmplification

section Orbit

variable {A B F T : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup F] [AddCommGroup T]

/-- The iterates of the Frobenius action on the read space:
`frIter Fr n` is the action of the `n`-fold composite Frobenius
correspondence, defined by recursion on the orbit index. -/
def frIter (Fr : B →+ B) : ℕ → (B →+ B)
  | 0 => AddMonoidHom.id B
  | n + 1 => Fr.comp (frIter Fr n)

/-- The zeroth iterate is the identity. -/
theorem frIter_zero (Fr : B →+ B) : frIter Fr 0 = AddMonoidHom.id B := rfl

/-- The successor iterate is one more Frobenius step. -/
theorem frIter_succ (Fr : B →+ B) (n : ℕ) :
    frIter Fr (n + 1) = Fr.comp (frIter Fr n) := rfl

/-- Pointwise form of the zeroth iterate. -/
@[simp] theorem frIter_zero_apply (Fr : B →+ B) (b : B) :
    frIter Fr 0 b = b := rfl

/-- Pointwise form of the successor iterate: each orbit member is the
Frobenius image of the previous one. -/
@[simp] theorem frIter_succ_apply (Fr : B →+ B) (n : ℕ) (b : B) :
    frIter Fr (n + 1) b = Fr (frIter Fr n b) := rfl

/-- THEOREM E (kernel stability): the charge-free kernel is stable
under every Frobenius iterate. Induction on the orbit index — the base
case is the charge-freeness hypothesis, the successor case is the
Galois equivariance of the Bockstein charge followed by `map_zero`. -/
theorem kernel_stable (delta : B →+ T) (Fr : B →+ B) (Frδ : T →+ T)
    (hδ : ∀ b, delta (Fr b) = Frδ (delta b)) :
    ∀ b : B, delta b = 0 → ∀ n : ℕ, delta (frIter Fr n b) = 0 := by
  intro b hb n
  induction n with
  | zero =>
    rw [frIter_zero_apply]
    exact hb
  | succ n ih =>
    rw [frIter_succ_apply, hδ, ih, map_zero]

/-- Kernel stability phrased on the actual charge kernel subgroup:
`AddMonoidHom.ker delta` is closed under every Frobenius iterate, so
the recyclable directions form a Galois-stable subspace. -/
theorem ker_stable (delta : B →+ T) (Fr : B →+ B) (Frδ : T →+ T)
    (hδ : ∀ b, delta (Fr b) = Frδ (delta b)) (b : B)
    (hb : b ∈ AddMonoidHom.ker delta) (n : ℕ) :
    frIter Fr n b ∈ AddMonoidHom.ker delta :=
  AddMonoidHom.mem_ker.mpr (kernel_stable delta Fr Frδ hδ b
    (AddMonoidHom.mem_ker.mp hb) n)

/-- THEOREM E (orbit amplification): every Frobenius iterate of a
charge-free class has an ACTUAL integral source, by coefficient
exactness applied pointwise (each iterate is charge-free by
`kernel_stable`). PRODUCER READING: the Frobenius orbit of one
recyclable direction is a whole family of recyclable directions — the
orbit of an actual cycle under the Frobenius correspondence. -/
theorem orbit_sources (red : A →+ B) (delta : B →+ T) (Fr : B →+ B)
    (Frδ : T →+ T)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (hδ : ∀ b, delta (Fr b) = Frδ (delta b)) :
    ∀ b : B, delta b = 0 → ∀ n : ℕ, ∃ a : A, red a = frIter Fr n b := by
  intro b hb n
  exact hexact (frIter Fr n b) (kernel_stable delta Fr Frδ hδ b hb n)

/-- The Frobenius orbit of the image of an ACTUAL integral cycle is
again actually sourced: integral sources are amplified along the
Frobenius orbit. -/
theorem orbit_of_sourced (red : A →+ B) (delta : B →+ T) (Fr : B →+ B)
    (Frδ : T →+ T)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (hδ : ∀ b, delta (Fr b) = Frδ (delta b)) (a : A) (n : ℕ) :
    ∃ a' : A, red a' = frIter Fr n (red a) :=
  orbit_sources red delta Fr Frδ hexact hδ (red a) (hzero a) n

/-- Uniform producer reading: one actual `ℕ`-indexed family of integral
cycles sources the entire Frobenius orbit simultaneously. -/
theorem orbit_source_family (red : A →+ B) (delta : B →+ T) (Fr : B →+ B)
    (Frδ : T →+ T)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (hδ : ∀ b, delta (Fr b) = Frδ (delta b)) :
    ∀ b : B, delta b = 0 → ∃ f : ℕ → A, ∀ n, red (f n) = frIter Fr n b := by
  intro b hb
  choose f hf using orbit_sources red delta Fr Frδ hexact hδ b hb
  exact ⟨f, hf⟩

/-- Span amplification: every finite sum of orbit members is
charge-free, hence has an actual integral source. The Frobenius orbit
of one charge-free class spans recyclable directions. -/
theorem orbit_sum_sources (red : A →+ B) (delta : B →+ T) (Fr : B →+ B)
    (Frδ : T →+ T)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (hδ : ∀ b, delta (Fr b) = Frδ (delta b))
    (s : Finset ℕ) (b : B) (hb : delta b = 0) :
    ∃ a : A, red a = ∑ i ∈ s, frIter Fr i b := by
  have hfree : delta (∑ i ∈ s, frIter Fr i b) = 0 := by
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    exact kernel_stable delta Fr Frδ hδ b hb i
  exact hexact _ hfree

/-- A torsion budget that kills the charge of one read kills the charge
of every Frobenius iterate of that read: the Galois action on the
charge group transports the budget along the orbit. -/
theorem orbit_of_torsion_killed (delta : B →+ T) (Fr : B →+ B)
    (Frδ : T →+ T)
    (hδ : ∀ b, delta (Fr b) = Frδ (delta b))
    (z : B) (d : ℤ) (hk : d • delta z = 0) :
    ∀ n : ℕ, d • delta (frIter Fr n z) = 0 := by
  intro n
  induction n with
  | zero =>
    rw [frIter_zero_apply]
    exact hk
  | succ n ih =>
    rw [frIter_succ_apply, hδ, ← map_zsmul, ih, map_zero]

/-- Combination with the owner's torsion-killing lift
(`GSTOwnerBottSupportLanding.lift_after_torsion_kill`): a torsion
budget that kills one charge makes every scaled Frobenius iterate of
the read actually sourced by an integral cycle. -/
theorem orbit_torsion_killed_sources (red : A →+ B) (delta : B →+ T)
    (Fr : B →+ B) (Frδ : T →+ T)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (hδ : ∀ b, delta (Fr b) = Frδ (delta b))
    (z : B) (d : ℤ) (hk : d • delta z = 0) (n : ℕ) :
    ∃ a : A, red a = d • frIter Fr n z :=
  GSTOwnerBottSupportLanding.lift_after_torsion_kill red delta hexact
    (frIter Fr n z) d (orbit_of_torsion_killed delta Fr Frδ hδ z d hk n)

/-- The orbit is Galois-stable as a set: the Frobenius image of any
orbit member is again an orbit member, namely the successor iterate. -/
theorem orbit_fr_stable (Fr : B →+ B) (n : ℕ) (b : B) :
    Fr (frIter Fr n b) = frIter Fr (n + 1) b :=
  (frIter_succ_apply Fr n b).symm

/-- THE READ ORBIT: reading commutes with the Frobenius iterates — the
read of an orbit member is the `FrF`-orbit of the read (the iterate
`frIter FrF` mirrors `frIter Fr` on the read space). This is the Galois
stability of the read of a recyclable direction. -/
theorem read_orbit (r : B →+ F) (Fr : B →+ B) (FrF : F →+ F)
    (hr : ∀ b, r (Fr b) = FrF (r b)) :
    ∀ (n : ℕ) (b : B), r (frIter Fr n b) = frIter FrF n (r b) := by
  intro n b
  induction n with
  | zero => rw [frIter_zero_apply, frIter_zero_apply]
  | succ n ih => rw [frIter_succ_apply, hr, ih, frIter_succ_apply]

end Orbit

#check frIter
#check frIter_zero
#check frIter_succ
#check frIter_zero_apply
#check frIter_succ_apply
#check kernel_stable
#check ker_stable
#check orbit_sources
#check orbit_of_sourced
#check orbit_source_family
#check orbit_sum_sources
#check orbit_of_torsion_killed
#check orbit_torsion_killed_sources
#check orbit_fr_stable
#check read_orbit
#print axioms frIter_zero
#print axioms frIter_succ
#print axioms frIter_zero_apply
#print axioms frIter_succ_apply
#print axioms kernel_stable
#print axioms ker_stable
#print axioms orbit_sources
#print axioms orbit_of_sourced
#print axioms orbit_source_family
#print axioms orbit_sum_sources
#print axioms orbit_of_torsion_killed
#print axioms orbit_torsion_killed_sources
#print axioms orbit_fr_stable
#print axioms read_orbit

end GSTFrobeniusOrbitAmplification
