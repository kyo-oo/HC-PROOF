/-
Copyright (c) 2026. The HC-Proof owner's GST hypothesis program.
-/
import GSTCanonicalGenuineFamily

/-!
# C-1 — RECYCLED CYCLE BIRTH: charge-free modular reads become ordinary algebraic cycles

## The producer law (execution-order item 3)

A charge-free modular read direction `x : F` — a letter of the modular read
space whose chosen section lift `s x` carries no Bockstein charge — is
converted, through the integral lifting layer, into an ACTUAL ordinary
algebraic cycle `Z : codimensionCycles V.X p` of the canonical genuine family
`canonicalGenuineFamilyOf inp V`.  The conclusion quantifies over cycles of
the corpus's native codimension-`p` cycle group
(`GSTGeometricRealizationStage2D.lean:42`), never over abstract rational
vectors.  The born cycle satisfies, simultaneously:

* `red Z = s x` — its finite-coefficient read IS the section lift (integral
  lifting layer: the exactness `hexact` of the read onto the Bockstein
  kernel produces the integral lift `a` with `red a = s x`, and `Z` is that
  lift);
* `r (red Z) = x` — its modular read is the given charge-free direction;
* `delta (red Z) = 0` — it carries no Bockstein charge (`hzero`);
* `cbar (ι Z) = red Z` and `H.cycleClass p Z = rat (ι Z)` — the weld: its
  read is the coefficient reduction of its integral class, and its rational
  cycle class in the canonical family is the rationalization of that
  integral class;
* `H.cycleClass p Z ∈ rationalHodgeSubspace (H.hodgeBigrading p)` — its class
  lands in the rational Hodge `(p,p)` subspace (the spine law
  `canonical_algebraic_is_hodge`, i.e. hypothesis gate G0-D).

## The layers (SHARED-BRIEF §2), kept distinct

1. **Integral source lattice** `Λ := codimensionCycles V.X p`, used only as
   an additive group (`→+` maps, `map_zsmul`, `map_zero`).  No `Module ℚ`
   structure on `Λ` is invoked anywhere in a proof.
2. **Finite-coefficient read** `red : Λ →+ B` into an `ell`-torsion group
   (`hB : ∀ b, (ell : ℤ) • b = 0`).  No scalar ring is placed on `B`.
3. **Torsion Bockstein** `delta : B →+ T` with `T` `ell`-torsion (`hT`).
4. **Charge recycling in characteristic `ell`**: `hzero`, `hexact`, the
   modular read `r : B →+ F`, the section `s : F →+ B`.  The additive proof
   pattern is the corpus's (`GSTOwnerBottSupportLanding.lean:447-472`, additive
   ports in `GSTIntegralChargeRecycling.lean:112-138`);
   `modular_read_is_torsion` shows `F` is `ell`-torsion, so the modular layer
   is genuinely finite-coefficient (a `Module ℚ F` typing would trivialize it:
   `GSTIntegralChargeRecycling.rational_typing_trivializes`).
5. **Integral lifting**: the witness `a : Λ` with `red a = s x`.
6. **Rational algebraic-cycle class, only at the landing**: `hweld` (the
   rational cycle class of the canonical family is the rationalization `rat`
   of the integral class `ι`), `hred` (the read is the coefficient reduction
   `cbar` of the integral class), and the Hodge landing.

## Newness and the batch

`new_cycle_not_in_old_span` transports an integral-span avoidance of the
direction `x` (against the reads of a family of previously born cycles) into
a rational-span avoidance of the born cycle's class (against their classes),
under the read-separation law `hsep`.  `recycled_batch_birth` runs the
producer for `k` charge-free directions at once, transports pairwise
span-avoidance of the directions into pairwise span-avoidance of the born
classes, and concludes `LinearIndependent ℚ` for the born classes via
`linearIndependent_of_forall_notMem_span` (pairwise span-avoidance over a
field is linear independence).

Every theorem is proved from the hypotheses stated; there are no placeholders,
no new axioms, and no kernel-bridging tactics.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

noncomputable section

open GSTCanonicalGenuineFamily GSTProjectiveOverC
open GSTGeometricRealizationStage2D GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G

namespace GSTRecycledCycleBirth

/-! ## §1 The modular read layer is `ell`-torsion, never rational -/

/-- The modular read space `F` is annihilated by `ell` as soon as the read
space `B` is and the section `s` splits the modular read `r`: every `y : F`
is `r (s y)`, and `r` is additive.  Hence the modular layer carries a genuine
finite-coefficient obstruction; a `Module ℚ F` structure would trivialize it
(`GSTIntegralChargeRecycling.rational_typing_trivializes`). -/
theorem modular_read_is_torsion {B F : Type*} [AddCommGroup B] [AddCommGroup F]
    (r : B →+ F) (s : F →+ B) (hsection : ∀ y, r (s y) = y)
    (ell : ℕ) (hB : ∀ b : B, (ell : ℤ) • b = 0) :
    ∀ y : F, (ell : ℤ) • y = 0 := by
  intro y
  have h1 : r ((ell : ℤ) • s y) = (ell : ℤ) • r (s y) := by
    rw [map_zsmul]
  calc (ell : ℤ) • y = (ell : ℤ) • r (s y) := by rw [hsection y]
    _ = r ((ell : ℤ) • s y) := h1.symm
    _ = r 0 := by rw [hB (s y)]
    _ = 0 := by rw [map_zero]

/-! ## §2 The producer theorem: birth of an ordinary cycle from a charge-free read -/

variable (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme) (p : Nat)

/-- **RECYCLED CYCLE BIRTH — the producer law over the canonical family.**
Let `Λ := codimensionCycles V.X p` be the actual codimension-`p` cycle group of
`V`, `red : Λ →+ B` the finite-coefficient read into the `ell`-torsion read
space `B`, `delta : B →+ T` the torsion Bockstein, and `r : B →+ F` the
modular read split by the section `s`.  If `x : F` is a charge-free direction
(`delta (s x) = 0`) then an ordinary cycle `Z : Λ` is born with `red Z = s x`
(the integral lift `a` of the section value, produced by the exactness
`hexact`), modular read `r (red Z) = x`, vanishing Bockstein charge (`hzero`),
and — through the weld `hred`/`hweld` — integral class `ι Z` reducing to the
read and rationalizing to the canonical family's cycle class, which lands in
the rational Hodge `(p,p)` subspace.  Layer discipline: `Λ`, `B`, `F`, `T`
and the integral class lattice `C` are used as additive groups only; the
rational cycle class appears only in the weld and the landing. -/
theorem recycled_cycle_birth
    {B F T C : Type*} [AddCommGroup B] [AddCommGroup F] [AddCommGroup T] [AddCommGroup C]
    (ell : ℕ) (hB : ∀ b : B, (ell : ℤ) • b = 0) (hT : ∀ t : T, (ell : ℤ) • t = 0)
    (red : codimensionCycles V.X p →+ B)
    (r : B →+ F) (delta : B →+ T)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (s : F →+ B) (hsection : ∀ y, r (s y) = y)
    (x : F) (hx : delta (s x) = 0)
    (cbar : C →+ B) (ι : codimensionCycles V.X p →+ C)
    (rat : C →+
      RationalSingularCohomology (canonicalGenuineFamilyOf inp V).analytification (2 * p))
    (hred : ∀ Z, red Z = cbar (ι Z))
    (hweld : ∀ Z, (canonicalGenuineFamilyOf inp V).cycleClass p Z = rat (ι Z)) :
    ∃ (Z a : codimensionCycles V.X p),
      red a = s x ∧
      red Z = red a ∧
      r (red Z) = x ∧
      delta (red Z) = 0 ∧
      (ell : ℤ) • delta (red Z) = 0 ∧
      (ell : ℤ) • x = 0 ∧
      cbar (ι Z) = red Z ∧
      (canonicalGenuineFamilyOf inp V).cycleClass p Z = rat (ι Z) ∧
      (canonicalGenuineFamilyOf inp V).cycleClass p Z ∈
        rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) := by
  -- The integral lifting layer: exactness of the read onto the Bockstein kernel.
  obtain ⟨a, ha⟩ := hexact (s x) hx
  refine ⟨a, a, ha, rfl, ?_, hzero a, hT _,
    modular_read_is_torsion r s hsection ell hB x, ?_, hweld a,
    canonical_algebraic_is_hodge inp V p a⟩
  · rw [ha, hsection]
  · rw [hred a]

/-! ## §3 The newness face: the born cycle's class avoids the old rational span -/

/- **The read-separation law** (stated inline as `hsep` in the theorems
below): for every index type `Idx`, every family `u : Idx → Λ` of previously
born cycles and every cycle `v`, if the rational class of `v` lies in the
rational span of the classes of the `u`-family, then the modular read of `v`
lies in the integral span of the reads of the `u`-family.  This is the honest
directional form of "the read is injective on the quotient by the old span":
the composite read `r ∘ red` sends the preimage of the old rational class
span into the corresponding integral read span, i.e. it descends to the
quotient of the cycle group by that preimage.  The converse direction (reads
detecting rational dependence) is not a law of this interface and is not
assumed. -/

/-- **NEW CYCLE, NOT IN THE OLD SPAN.**  Let `oldZ : Fin k → Λ` be a family of
previously born cycles with reads `r (red (oldZ i))`, and let `Z` be a cycle
whose modular read is the direction `x` (the output of `recycled_cycle_birth`).
If `x` avoids the integral span of the old reads and the read-separation law
`hsep` holds, then the rational cycle class of `Z` avoids the rational span of
the old classes: the producer manufactures a cycle genuinely new against the
old family.  Since `F` is `ell`-torsion (`modular_read_is_torsion`), integer
combinations of reads are the same as `ZMod ell`-combinations under the
canonical finite-coefficient structure, so the hypothesis on `x` is exactly
the finite-coefficient independence of the direction from the old reads. -/
theorem new_cycle_not_in_old_span
    {B F : Type*} [AddCommGroup B] [AddCommGroup F]
    (red : codimensionCycles V.X p →+ B) (r : B →+ F)
    (k : ℕ) (oldZ : Fin k → codimensionCycles V.X p)
    (hsep : ∀ (Idx : Type) (u : Idx → codimensionCycles V.X p)
        (v : codimensionCycles V.X p),
        (canonicalGenuineFamilyOf inp V).cycleClass p v ∈
          Submodule.span ℚ
            (Set.range (fun i => (canonicalGenuineFamilyOf inp V).cycleClass p (u i))) →
        r (red v) ∈ Submodule.span ℤ (Set.range (fun i => r (red (u i)))))
    (x : F) (hnew : x ∉ Submodule.span ℤ (Set.range (fun i => r (red (oldZ i)))))
    (Z : codimensionCycles V.X p) (hZread : r (red Z) = x) :
    (canonicalGenuineFamilyOf inp V).cycleClass p Z ∉
      Submodule.span ℚ
        (Set.range (fun i => (canonicalGenuineFamilyOf inp V).cycleClass p (oldZ i))) := by
  intro hmem
  have h1 := hsep (Fin k) oldZ Z hmem
  rw [hZread] at h1
  exact hnew h1

/-! ## §4 Independence transport: pairwise span-avoidance is linear independence over ℚ -/

/-- Over `ℚ`, a finite family of classes is linearly independent as soon as
each member avoids the rational span of all the others: a nontrivial relation
`∑ i, g i • c i = 0` with `g j ≠ 0` isolates `c j` as a rational multiple of
the sum over the other indices.  Hence the batch of `recycled_batch_birth`
produces `LinearIndependent ℚ` classes. -/
theorem linearIndependent_of_forall_notMem_span {k : ℕ} {W : Type*} [AddCommGroup W]
    [Module ℚ W] (c : Fin k → W)
    (h : ∀ j : Fin k, c j ∉
      Submodule.span ℚ (Set.range (fun i : {i : Fin k // i ≠ j} => c i.1))) :
    LinearIndependent ℚ c := by
  rw [Fintype.linearIndependent_iff (R := ℚ)]
  intro g hg j
  by_contra hgj0
  have hgj : g j ≠ 0 := hgj0
  refine h j ?_
  have hg' : g j • c j + ∑ i ∈ Finset.univ.erase j, g i • c i = 0 := by
    rw [add_comm]
    exact Eq.trans (Finset.sum_erase_add Finset.univ (fun i => g i • c i) (Finset.mem_univ j)) hg
  have hneg : g j • c j = -(∑ i ∈ Finset.univ.erase j, g i • c i) :=
    eq_neg_of_add_eq_zero_left hg'
  have hcj : c j = (g j)⁻¹ • -(∑ i ∈ Finset.univ.erase j, g i • c i) := by
    have h1 : (g j)⁻¹ • (g j • c j) = c j := inv_smul_smul₀ hgj (c j)
    rw [hneg] at h1
    exact h1.symm
  rw [hcj]
  refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ ?_))
  intro i hi
  exact Submodule.smul_mem _ _
    (Submodule.subset_span
      (Set.mem_range_self (⟨i, (Finset.mem_erase.mp hi).1⟩ : {i : Fin k // i ≠ j})))

/-! ## §5 The batch form: `k` charge-free directions, `k` mutually new cycles -/

/-- **RECYCLED BATCH BIRTH.**  From `k` charge-free directions
`dir : Fin k → F` (each in the kernel of the composed charge map
`(delta.comp s).ker`) that pairwise avoid each other's integral read spans,
`k` actual cycles `Z : Fin k → Λ` are born, pointwise by the producer chain of
`recycled_cycle_birth`, with:

* integral lifts `red (Z i) = s (dir i)` and modular reads `r (red (Z i)) = dir i`;
* vanishing Bockstein charges `delta (red (Z i)) = 0`;
* the weld: `cbar (ι (Z i)) = red (Z i)` and the canonical family's rational
  cycle class `H.cycleClass p (Z i) = rat (ι (Z i))`;
* the Hodge landing of every class;
* the independence transport: each born class avoids the rational span of all
  the other born classes, and the born classes are `LinearIndependent ℚ`. -/
theorem recycled_batch_birth
    {B F T C : Type*} [AddCommGroup B] [AddCommGroup F] [AddCommGroup T] [AddCommGroup C]
    (ell : ℕ) (hB : ∀ b : B, (ell : ℤ) • b = 0)
    (red : codimensionCycles V.X p →+ B)
    (r : B →+ F) (delta : B →+ T)
    (hzero : ∀ a, delta (red a) = 0)
    (hexact : ∀ b, delta b = 0 → ∃ a, red a = b)
    (s : F →+ B) (hsection : ∀ y, r (s y) = y)
    (cbar : C →+ B) (ι : codimensionCycles V.X p →+ C)
    (rat : C →+
      RationalSingularCohomology (canonicalGenuineFamilyOf inp V).analytification (2 * p))
    (hred : ∀ Z, red Z = cbar (ι Z))
    (hweld : ∀ Z, (canonicalGenuineFamilyOf inp V).cycleClass p Z = rat (ι Z))
    (k : ℕ) (dir : Fin k → F)
    (hdir : ∀ i, dir i ∈ (delta.comp s).ker)
    (hindep : ∀ j : Fin k, dir j ∉
      Submodule.span ℤ (Set.range (fun i : {i : Fin k // i ≠ j} => dir i.1)))
    (hsep : ∀ (Idx : Type) (u : Idx → codimensionCycles V.X p)
        (v : codimensionCycles V.X p),
        (canonicalGenuineFamilyOf inp V).cycleClass p v ∈
          Submodule.span ℚ
            (Set.range (fun i => (canonicalGenuineFamilyOf inp V).cycleClass p (u i))) →
        r (red v) ∈ Submodule.span ℤ (Set.range (fun i => r (red (u i))))) :
    ∃ (Z : Fin k → codimensionCycles V.X p),
      (∀ i, red (Z i) = s (dir i)) ∧
      (∀ i, r (red (Z i)) = dir i) ∧
      (∀ i, delta (red (Z i)) = 0) ∧
      (∀ i, (ell : ℤ) • dir i = 0) ∧
      (∀ i, cbar (ι (Z i)) = red (Z i)) ∧
      (∀ i, (canonicalGenuineFamilyOf inp V).cycleClass p (Z i) = rat (ι (Z i))) ∧
      (∀ i, (canonicalGenuineFamilyOf inp V).cycleClass p (Z i) ∈
        rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p)) ∧
      (∀ j : Fin k, (canonicalGenuineFamilyOf inp V).cycleClass p (Z j) ∉
        Submodule.span ℚ
          (Set.range (fun i : {i : Fin k // i ≠ j} =>
            (canonicalGenuineFamilyOf inp V).cycleClass p (Z i.1)))) ∧
      LinearIndependent ℚ
        (fun i => (canonicalGenuineFamilyOf inp V).cycleClass p (Z i)) := by
  -- Pointwise producer: one integral lift per charge-free direction.
  have hborn : ∀ i : Fin k, ∃ a : codimensionCycles V.X p, red a = s (dir i) :=
    fun i => hexact (s (dir i)) (AddMonoidHom.mem_ker.mp (hdir i))
  have hex : ∃ Z : Fin k → codimensionCycles V.X p, ∀ i, red (Z i) = s (dir i) :=
    ⟨fun i => Classical.choose (hborn i), fun i => Classical.choose_spec (hborn i)⟩
  obtain ⟨Z, hZ⟩ := hex
  have hread : ∀ i, r (red (Z i)) = dir i := by
    intro i
    rw [hZ i, hsection]
  -- Independence transport: apply the separation law to the subfamily of all
  -- born cycles other than the j-th one.
  have hspan : ∀ j : Fin k, (canonicalGenuineFamilyOf inp V).cycleClass p (Z j) ∉
      Submodule.span ℚ
        (Set.range (fun i : {i : Fin k // i ≠ j} =>
          (canonicalGenuineFamilyOf inp V).cycleClass p (Z i.1))) := by
    intro j hmem
    have h1 : r (red (Z j)) ∈
        Submodule.span ℤ
          (Set.range (fun i : {i : Fin k // i ≠ j} => r (red (Z i.1)))) :=
      hsep {i : Fin k // i ≠ j} (fun i : {i : Fin k // i ≠ j} => Z i.1) (Z j) hmem
    have heq : (fun i : {i : Fin k // i ≠ j} => r (red (Z i.1)))
        = (fun i : {i : Fin k // i ≠ j} => dir i.1) := by
      funext i
      exact hread i.1
    rw [heq, hread j] at h1
    exact hindep j h1
  exact ⟨Z, hZ, hread, fun i => hzero (Z i),
    fun i => modular_read_is_torsion r s hsection ell hB (dir i),
    fun i => (hred (Z i)).symm, fun i => hweld (Z i),
    fun i => canonical_algebraic_is_hodge inp V p (Z i), hspan,
    linearIndependent_of_forall_notMem_span
      (fun i => (canonicalGenuineFamilyOf inp V).cycleClass p (Z i)) hspan⟩

/-! ## Receipts (no placeholder gap anywhere in this module) -/

#check @modular_read_is_torsion
#check @recycled_cycle_birth
#check @new_cycle_not_in_old_span
#check @recycled_batch_birth
#check @linearIndependent_of_forall_notMem_span

#print axioms modular_read_is_torsion
#print axioms recycled_cycle_birth
#print axioms new_cycle_not_in_old_span
#print axioms recycled_batch_birth
#print axioms linearIndependent_of_forall_notMem_span

end GSTRecycledCycleBirth

end -- noncomputable section

/-!
MODULE STATUS (Round 2, task 2-a / C-1 — recycled cycle birth, PRODUCER FORM).

The producer chain, every step a theorem:

1. `hexact (s x) hx` produces the integral source packet `a : Λ` with
   `red a = s x` (integral lifting layer; `hx : delta (s x) = 0` is the
   charge-freeness of the direction).
2. `hsection` turns it into the modular read: `r (red a) = r (s x) = x`.
3. `hzero`, `hT` and `modular_read_is_torsion` record the charge and torsion
   receipts of the born read.
4. `hred`/`hweld` land the read on the integral class and the integral class
   on the rational cycle class of the canonical family (the weld).
5. `canonical_algebraic_is_hodge` (spine gate G0-D) lands the class in the
   rational Hodge `(p,p)` subspace.
6. `new_cycle_not_in_old_span` / `recycled_batch_birth` transport integral
   span-avoidance of the directions into rational span-avoidance of the born
   classes under the read-separation law; `linearIndependent_of_forall_notMem_span`
   upgrades to `LinearIndependent ℚ`.

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms;
expected axiom set for every `#print axioms` receipt above:
`[propext, Classical.choice, Quot.sound]`.  REGISTRATION NOTE for the push
protocol (WAVE2 §P): register as a NEW ROOT of `GSTHodgeProofSpineLib`
(commander-level decision); the import cone is the canonical family module
alone (`GSTCanonicalGenuineFamily`), hence Mathlib + the spine cone + the
closed-correspondence algebra.  Nothing in this module blocks registration.
-/
