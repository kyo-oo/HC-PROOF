# Coprime wave fusion — 2026-12-13

Base: a1318a324627cfe6e29ffead5ce2f3282df3afdd (Wave 20).
Source: `GSTCoprimeWaveFusion.lean`. 24 theorem declarations.
The module was independently checked with the repository's pinned
Lean 4.33.0-rc2 and cached Mathlib using
`lake env lean GSTCoprimeWaveFusion.lean` (exit 0).
All sixteen principal printed axiom receipts contain only
`propext, Classical.choice, Quot.sound`.

## The actual advance

The original GST certificate requires a cyclic realized word, not
necessarily a nilpotent successor fold. The latter is a sufficient
construction in the cardinal-capacity route, not a requirement in
`NativeGSTSingleFoldOrbitLaw`.

A single native seed z and a native/Betti commuting fold N,T give
cl(p(N)z)=p(T)cl(z) for every finite rational polynomial p. If the seed's
Betti class decomposes into sectors with pairwise coprime annihilators,
Bezout projections extract each sector in the same native cycle group.
In particular individual sector cycles need not be assumed.

1. `waveSpan_add_eq_sup_of_coprime`: exact two-sector orbit-span fusion.
2. `finite_seed_mem_fused_wave`, `fused_wave_eq_top`: finite fusion.
3. `native_polynomial_return`: exact source readout, no infinite Chow sum.
4. `two_sector_native_source`, `linear_quadratic_native_sources`:
   explicit input-native-source constructions.
5. `exists_native_seed_hitting_each_sector`: a finite family of nonzero
   geometric detector values, possibly on different cycles, has one
   common native seed. Uses proper-kernel avoidance over Q.
6. `independent_prefix_of_irreducible` and
   `waveSpan_eq_sector_of_irreducible`: a nonzero seed in an irreducible
   sector of dimension equal to annihilator degree is automatically cyclic.
7. `native_cyclic_of_irreducible_sector_detectors`: combines all the
   preceding ingredients, yielding one cyclic native seed and native
   surjectivity on the supplied chart.

## Three-channel Weil readout

Use the existing model in GSTQuadraticBlockOrbit and GSTWeilSeedDiscriminator.
For the realized fold with ambient eigenvalue 25 and quadratic relation
T²w = -14Tw - 625w, the gap is 1600. For cl(z)=v+w,
the exact native formulas are

    z_v = (N²z + 14Nz + 625z)/1600
    z_w = z - z_v.

They require actual geometric commutation and a genuinely mixed native seed.
They are not claims that a cycle with a nonzero Weil projection has been
constructed on an arbitrary fourfold. One nonzero actual primitive detector
value plus ambient nonvanishing suffices to construct a mixed seed.

## Scope and next mathematical target

This is an abstract, rank-agnostic native/Betti linear-algebra module,
not a new G0 input construction or a proof of universal geometric
source existence. The exact unresolved requirement on a chart with the
stated realized multiplicity-one spectrum is

    for each nonzero sector i, there exists an actual native cycle z
    whose projection P_i(cl(z)) is nonzero.

For general charts, multiplicity-one/coprime sector decomposition and
the shared realized fold must also be supplied; no universal spectrum is
asserted. The general theorem does not solve those problems by naming
them. The direct GST word landing (not the artificial successor shift)
is the appropriate downstream use. The previous universal proposition
and all existing definitions are left unchanged.

The earlier finite-line apex already establishes the orbit law on its
constructed family; Wave 20 develops a different capacity-route
formalization. Do not make that model-specific nilpotent supply a
mandatory prerequisite for an original GST certificate.

## Joint-character collision resolution (second pass)

Three more checked theorems handle collisions across a finite family of
folds. `exists_joint_character_separator` gives rational coefficients c_k
such that all sector eigenvalues mu_i = sum_k c_k chi_i(k) are distinct,
provided the joint characters chi_i are distinct. The proof avoids the
finite family of proper hyperplanes indexed by pairs of distinct sectors.
`native_combined_fold_return` proves that the same coefficients preserve
exact native/Betti commutation. `native_cyclic_of_joint_character_detectors`
then constructs one cyclic native seed and proves surjectivity for a family
of one-dimensional, jointly separated, actually detected sectors.

The rational sum is compatible with the existing `realizedWordPair`
(definition in GSTClassicalHodgeRealizedClosedCorrespondenceAlgebra), whose
list entries already are rational multiples of genuine letters. The
abstract theorem is not itself a construction of those geometric letters
or their native detections on arbitrary X. It closes the finite
joint-character collision and fusion obligations under its stated inputs.
