/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne

/-!
# The corpus's `objEquiv_objMk₁` bridge

Wave-13 strike 82: the pin owns
`Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne` and
`Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy`
declaration-for-declaration with the former local backports (verified
against the pin's own files), so `PrismSimplicialHomotopy` now imports the
pin's modules directly and the backports are retired from the import graph
(dissolving the duplicate-declaration diamonds that broke
`SingularHomologyQ`/`SubChainSubspaceBridge` at the Q-tower's first CI
exposures, runs 46442347132/46444343277).  This file carries the ONE
declaration the StdSimplexOne backport carried beyond the pin's file: the
corpus's `objEquiv_objMk₁` bridge, verbatim.
-/

universe u

namespace SSet

namespace stdSimplex

/-- The corpus's bridge: the `objEquiv` image of `objMk₁ i` is the simplex-category
morphism `toMk₁ i` (defeq at the pin's own definitions). -/
lemma objEquiv_objMk₁ {n : ℕ} (i : Fin (n + 2)) :
    objEquiv (objMk₁.{u} i) = SimplexCategory.toMk₁ i := rfl

end stdSimplex

end SSet
