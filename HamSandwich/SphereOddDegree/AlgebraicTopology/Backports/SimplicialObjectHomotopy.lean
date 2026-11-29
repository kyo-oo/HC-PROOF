/-
Copyright (c) 2025 Fabian Odermatt. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabian Odermatt
-/
import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy

/-!
# Simplicial homotopies of simplicial objects

**Local backport shim.**  Upstream Mathlib
`Mathlib/AlgebraicTopology/SimplicialObject/Homotopy.lean` is present VERBATIM
at the pinned Mathlib `v4.33.0-rc2`
(commit `51e6992efd06126df61a496bebf8f49482a4e129`), so this module is now a
thin re-export: the corpus's declaration names ride transitively from the
pin's own CI-green file, and the ambient simp/rule context is Mathlib's own
(the wave-13 strike-48 receipt, run 46211984182: the pin-verbatim
`SimplicialObjectChainHomotopy` proofs' `aesop`/`grind` calls starve on the
v4.28-era vendored module's smaller ambient set — the same declarations from
Mathlib's own module restore the ground-truth context).  The corpus import
paths are kept stable for the consumers.

This file defines the notion of a combinatorial simplicial homotopy between two
morphisms of simplicial objects.

## References

* [nLab, *Simplicial Homotopy*](https://ncatlab.org/nlab/show/simplicial+homotopy)
-/
