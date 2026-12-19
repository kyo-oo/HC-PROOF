import Mathlib

/-!
# C-1r — THE CANCELLER'S ANTISYMMETRY (obligation C, algebraic support)

The ruling involution at the quadric world (the constructed
`quadricRulingInvolution m`, `GSTQuadricRulingAction.lean:12-13`, an isomorphism
whose square is the identity) and the world's genuine Bockstein charge read
`delta` must satisfy the antisymmetry law `delta (σ x) = - delta x`.  This
module delivers exactly the abstract algebraic laws that the geometric
instantiation must satisfy:

* `canceller_pair_uncharged` — the canceller pair `x + σ x` is uncharged
  (`map_add`, the antisymmetry law, `add_neg_cancel`);
* `antisymmetry_vs_invariance_tension` — antisymmetry and invariance under the
  same involution coexist only when the charge vanishes identically (a
  2-torsion-freeness hypothesis on the charge group converts `2 • delta x = 0`
  into `delta x = 0`; `AddMonoidHom.ext` concludes).

The geometric instantiation at the quadric world (the constructed involution as
`σ`, the world's genuine Bockstein as `delta`, cf. the corrected telescope read
`GSTExoticSpaceConstruction.lean:17-35`) is the remaining input for obligation
C; this module delivers the algebraic laws the instantiation must satisfy.

Honesty ledger: every statement is proved unconditionally.  No `sorry`,
no new axioms, no `native_decide`.  Repo law: no local Lean — the GitHub CI
lane owns the kernel check.
-/

/-- The canceller's charge-antisymmetry law: the involution `σ` reverses the
charge read `delta`. -/
def ChargeAntisymmetry {Λ T : Type} [AddCommGroup Λ] [AddCommGroup T]
    (σ : Λ →+ Λ) (delta : Λ →+ T) : Prop := ∀ x, delta (σ x) = - delta x

/-- The canceller pair is uncharged: from `ChargeAntisymmetry σ delta` we get
`delta (x + σ x) = 0`, by `map_add`, the antisymmetry law, and `add_neg_cancel`
(`a + -a = 0`). -/
theorem canceller_pair_uncharged {Λ T : Type} [AddCommGroup Λ] [AddCommGroup T]
    (σ : Λ →+ Λ) (delta : Λ →+ T) (h : ChargeAntisymmetry σ delta) (x : Λ) :
    delta (x + σ x) = 0 := by
  rw [map_add, h x]
  exact add_neg_cancel (delta x)

/-- Antisymmetry vs invariance tension: if the same read `delta` is both
antisymmetric and invariant under `σ`, then `delta x = - delta x` for every
`x`, hence `(2 : ℤ) • delta x = 0` (by `two_zsmul`), and a 2-torsion-free
charge group forces `delta x = 0`; `AddMonoidHom.ext` promotes the pointwise
vanishing to `delta = 0`. -/
theorem antisymmetry_vs_invariance_tension {Λ T : Type} [AddCommGroup Λ] [AddCommGroup T]
    (σ : Λ →+ Λ) (delta : Λ →+ T)
    (hanti : ChargeAntisymmetry σ delta)
    (hinv : ∀ x, delta (σ x) = delta x)
    (htwo : ∀ t : T, (2 : ℤ) • t = 0 → t = 0) :
    delta = 0 := by
  refine AddMonoidHom.ext fun x => ?_
  have hdx : delta x = -delta x := (hinv x).symm.trans (hanti x)
  have h3 : delta x + -delta x = 0 := add_neg_cancel (delta x)
  rw [← hdx] at h3
  have h4 : (2 : ℤ) • delta x = 0 := (two_zsmul (delta x)).trans h3
  rw [AddMonoidHom.zero_apply]
  exact htwo _ h4

-- The world index `m` parameterizes the intended geometric instantiation; the
-- algebraic content of the statement is world-independent, hence the selective
-- linter silence on the unused index.
set_option linter.unusedVariables false in
/-- The world-indexed existence statement: at the quadric world `m` there are a
lattice `Λ`, a charge group `T`, an involution `σ` and a charge read `delta`
satisfying `ChargeAntisymmetry σ delta`.  The geometric instantiation at the
quadric world (the constructed involution as `σ`, the world's genuine Bockstein
as `delta`) is the remaining input for obligation C; this module delivers the
algebraic laws the instantiation must satisfy. -/
def QuadricChargeAntisymmetry (m : ℕ) : Prop :=
  ∃ (Λ T : Type) (_ : AddCommGroup Λ) (_ : AddCommGroup T)
    (σ : Λ →+ Λ) (delta : Λ →+ T), ChargeAntisymmetry σ delta

/-! ## Receipts (C-1r)
`#check` + `#print axioms` for the delivered declarations.  Printed by
`lake build` (comparator gate).  The axiom set must be the standard Mathlib
triad (`propext`, `Quot.sound`, `Classical.choice`) — any `sorryAx` here means
this module's proofs are broken. -/

#check @ChargeAntisymmetry
#check @canceller_pair_uncharged
#check @antisymmetry_vs_invariance_tension
#check @QuadricChargeAntisymmetry

#print axioms canceller_pair_uncharged
#print axioms antisymmetry_vs_invariance_tension
