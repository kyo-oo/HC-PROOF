# SRC02-3 — saturation audit after complement torsion and moving denominators

## Assignment
Audit (a) the quotient `Sat L/L ≅ C′_tors/δ(T_B)` (0653 §7), (b) the odd-`n` "repair" (support mod-`n` classes
die in `H³(U,Λ/n)`; restriction injective), (c) which denominators are fixed, (d) the 0723 singular-stratum
localization. Paper level, no Lean. Time-boxed to 25 min; (b) even-`n` is left OPEN (see honest label).

## Answer in one sentence (PROVED-PAPER for (a),(c),(d); PROVED-PAPER for odd `n` in (b) with two named standard
inputs; OPEN for even `n` in (b), with no loss to the modular criterion)
The quotient formula is correct as stated; the odd-`n` architecture kills the free saturation defect because every
mod-`n` support class in total degree 3 is a complement class pushed by `δ_n`; the only denominator that grows with
`n` is the neutralizing cover degree `d` (all lattice/Bezout/tangency factors are fixed for fixed `U`, `Δ`, `deg S`);
the singular-stratum localization is correct and the global lift is automatic iff `H⁰(Z_reg,Λ_Q)=0`.

## Result

### (a) The quotient formula — PROVED-PAPER (correct as stated)
Setup: `U` smooth affine 3-fold (CW ≤ 3, so `H⁴(U,Λ)=0`), `W := U\D`, `A=H³(U,Λ)`, `B=H³(W,Λ)`,
`C=H⁴_D(U,Λ)`, `δ` the connecting map of the localization triangle `i_*i^!Λ → Λ → j_*j^*Λ`:
`H³_D(U,Λ) → A →^{res} B →^{δ} C → H⁴(U,Λ)`. Let `C′=ker(C→H⁴(U,Λ))` (= `C` here). Then `L:=im(A→B)=ker δ`,
`B/L ≅ C′` (first Noether isomorphism). With `T_B=B_tors`, `B′:=B/T_B` (free), `L′:=im(A→B′)=(L+T_B)/T_B`
(this is the doc's `L`), `Sat L′/L′ := (B′/L′)_tors`:
* `(C′/δ(T_B))_tors = C′_tors/δ(T_B)`: if `mc ∈ δ(T_B) ⊂ C′_tors` then `c ∈ C′_tors`.
* `B′/L′ ≅ B/(L+T_B) ≅ C′/δ(T_B)`, so `(B′/L′)_tors = C′_tors/δ(T_B)`. Hence **`Sat L′/L′ ≅ C′_tors/δ(T_B)`**.
Refinement (torsion bookkeeping): `0 → T_B/(T_B∩L) → Sat_B(L)/L → Sat L′/L′ → 0`, where `Sat_B(L)` is the
saturation in `B`. So the total saturation defect = (complement torsion not caught by `A`) ⊕ (the claimed quotient);
only the second is a *free* defect visible to the minimal W4 lift (rationally `T_B` is invisible). ✔
Bockstein/UCT: `0 → H^k(−,Λ)/n → H^k(−,Λ/n) →^{β} H^{k+1}(−,Λ)[n] → 0` for `− = W, D`; `β_D∘δ_n = δ∘β_W`
(naturality of connecting maps for `0→Λ→Λ→Λ/n→0` against the localization triangle). Therefore
`H⁴_D(U,Λ)[n] = im(β_D: H³_D(U,Λ/n) →·)` and `T_B[n] = im(β_W: H²(W,Λ/n) →·)`.
Corollary (the real content of the "repair"): if `H³_D(U,Λ/n) → H³(U,Λ/n)` is zero for all `n` in a set `S`, then
`H⁴_D(U,Λ)[n] ⊂ δ(T_B)` for `n ∈ S`; if `S` is cofinal, `C_tors = δ(T_B)` and `Sat L′/L′ = 0`. If `S` = odd `n`
only, then `2^a·C_tors ⊂ δ(T_B)` and `Sat L′/L′` is a **2-group** (no bound on its exponent is obtained).

### (b) Odd-`n` architecture — PROVED-PAPER (odd `n`), OPEN (even `n`)
Architecture (0653 §7): level-`n` cover `π:U_n→U`, deck group `G`, `Λ/n` trivial upstairs; two generic upstairs
divisors `F₁={f₁=0}`, `F₂={f₂=0}` (sections of `π*O(d)`, `d` a multiple of the boundary degree, so line classes are
principal on `U_n`); reduced images `D₁=π(F₁)`, `D₂=π(F₂)`, `D=D₁∪D₂`. Support MV (0653 §4 indexing, verified on
`{xyz=0}⊂ℂ³`): `E1^{−(r−1),q}=⊕H^{q−2r}(S_I°,Λ/n)(−r)`, total `q−(r−1)`. Total degree 3 receives only
r=1 (`H¹(D_i°)(−1)`, single residues) and r=2 (`H⁰(Σ°)(−2)`, double residues along double curves `Σ`: cross-colour
`C′_c=π(F₁∩g^cF₂)` and same-colour images); r=3 contributes `H^{−1}=0`. ✔ "triple no total 3".
Claim: `H³_D(U,Λ/n) → H³(U,Λ/n)` is zero. By the mod-`n` localization LES (`H⁴(U,Λ/n)=0`) this is equivalent to
`δ_n:H²(W,Λ/n)→H³_D(U,Λ/n)` surjective, i.e. to injectivity of `H³(U,Λ/n)→H³(W,Λ/n)`. Proof by induction on the MV
filtration (`F^{-1}H³_D ≅ ⊕H⁰(Σ°)(−2)` because `d1` into the singles is the Gysin of *principal* line classes, zero):
1. Double residue `v∈Λ/n` on `C′_c`: `w=tr_π(v·dlog f₁ ∧ dlog(f₂∘g^{-c}))∈H²(W,Λ/n)`. Its double residue is `v`
   (single-translate trace; the equivariant symmetrization would give `d·v=0` since `n | d`). Residues commute with
   the finite étale trace. Same for same-colour `Σ_a=π(F₁∩g^aF₁)` using `dlog f₁∧dlog(f₁∘g^{-a})`.
2. Subtract; the remainder has zero double residue, so it is a tuple of single residues `α_i∈H¹(D_i°,Λ/n)(−1)`
   (gr⁰ = `E∞^{0,3}`, no incoming differential). Lift `α_i` to the smooth stratum upstairs (`F₁° → D₁°` iso over
   the dense stratum), extend by **affine Lefschetz** (`π₁(F₁∩V) ≅ π₁(V)`, `V=U_n\π^{-1}(D₂)` smooth affine,
   `F₁∩V` a smooth ample hypersurface section — INPUT I1), then `tr(α̃ ∧ dlog f₁)` has residue `α_i`. ✔
So every mod-`n` support class of total degree 3 is `δ_n(w)`, and its Bockstein is `δ(β_W w) ∈ δ(T_B)`. ✔
"Despite huge `H⁴_D` torsion": the torsion is real (`H⁴_D(U,Λ)[n] ⊇ Λ/n` per double stratum) but lies in `δ(T_B)`.
Where 2 enters: a same-colour pair `{F₁,g^aF₂}`-type whose unordered pair is stabilized by an involution (`2a=0`)
has both preimage points on the *same* curve, so the trace of a `dlog∧dlog` class doubles: residue `2v`; halving
needs `2∈(ℤ/n)^×`, i.e. odd `n`. For odd `n` the level group has odd order, so this case does not even arise.
Even `n=2^k` (OPEN): the halving is unavailable at swap-stabilized same-colour strata; the construction yields only
even double residues there, so a class with odd residue is *not reached by this construction*. Whether it lies in
`im δ_n` by another route is not settled; if not, it has nonzero image in `H³(U,Λ/2^k)` and its Bockstein is a
`2^k`-torsion class in `H⁴_D(U,Λ)` not in `δ(T_B)` — a genuine 2-primary free-saturation defect, exactly the
`μ₂/μ₄` level. I did not complete this (time). Note for `n=2` the deck group contains transvections whose
invariants on `Λ/2` are nonzero, so such residues can be nonzero.
Loss for the criterion: **none**. "γ mod n is a Gysin sum of reductions of global integral classes" for unbounded
*odd* `n` gives `γ|_{W_K} ∈ n·H³(W_K,Λ)` for unbounded odd `n`, which already forces `γ|_{W_K}=0` in the f.g. group.
Prime-to-2 statement: the modular criterion is valid with `n` restricted to odd integers. The 2-primary gap only
matters if one insists on `n=2^k` support presentations.

### (c) Moving denominators — PROVED-PAPER (classification)
Audited denominators, with `n` the level, `D_n` the support, `d_k` the neutralizing cover degree:
| factor | source | fixed / grows |
|---|---|---|
| `e` (uniform torsion exponent, §4) | `e0·e1·e2` from `Tor H¹(U,V)`, `Ext H₁` of pair curves, `Tor H²(U,V)` | **FIXED** (depends on `U,Λ` only) — for smooth transverse SNC unions only |
| `e0` ambient compact torsion (tangency, §7) | Artin + duality on the compact base | **FIXED** |
| `lcm(m_i)` | tangency orders to `Δ` | grows with `deg S`, **FIXED in `n`** |
| Bezout `m_i·deg C_i ≤ deg S·deg Δ` | intersection multiplicity in `S∩Δ` | valid, **FIXED** given `deg S, Δ`; requires `Δ` a hypersurface and tangency along curves in `S∩Δ` |
| `α²` | the class | FIXED (nonzero integer) |
| `d` (cover degree) | `v_ℓ(d) ≥ k − e` (0653 §2) | **GROWS with `n`** — the only growing factor |
| `K` f.g. by finitely many supports (0723) | `B=H³(U,Λ)` Noetherian | FIXED: finitely many support images generate `K`; the complement `W_K` is fixed; divisibility by unbounded `n` in the f.g. `H³(W_K,Λ)` forces zero. No denominator. |
Failure of the uniform bound `e` for level-cover supports (§4 last paragraph) is real but harmless: the unbounded
torsion is `δ(T_B)`-absorbed for odd `n` (part (b)).
**Failure mode (precise statement).** The criterion fails for a class `γ` iff for every fixed finite union `D_K` of
actual supports and every unbounded set of levels `n`, the only presentations `γ mod n = Σ_j ū_{j,n}` with
`u_{j,n} ∈ H³_{D_{j,n}}(U,Λ)` integral require `D_{j,n}` to vary with `n` in such a way that the integral classes
`u_{j,n}` are not reductions of classes supported on a fixed union, i.e. `γ − Σ_j u_{j,n} = n·x_n` with `x_n ∈ B`
but `γ|_{W_K} = n·x_n|_{W_K} ∉ 0` for all fixed `W_K`. Equivalently: `γ|_{W_K}` is nonzero in `H³(W_K,Λ)` for every
fixed `W_K` while being divisible by unboundedly many `n` *after* moving to supports that depend on `n`. In a f.g.
group this is impossible unless the moving supports are essential — so the criterion cannot fail by a growing
*lattice* denominator; it can only fail because the hypothesis (integral global lifts on actual supports) is false.
The one place a growing denominator can still hide is the singular-stratum correction of (d) when
`H⁰(Z_reg,Λ_Q) ≠ 0`: there the needed correction is `(1/n)·∂(u_int) ∈ im ∂`, which is a condition that can fail for
all `n` or for none — it is not controlled by any fixed exponent.

### (d) Singular supports (0723 l.21–22) — PROVED-PAPER (correct, with two precisions)
For `Z=Sing D ⊂ D ⊂ U` closed of codim ≥ 2: purity (Quillen/Gabber, local systems) gives `H³_Z(U,Λ)=0` (also with
`Λ/n`). So in `0 → H³_D(U,Λ) → H³_{D_reg}(U\Z,Λ) →^{∂} H⁴_Z(U,Λ) → H⁴_D(U,Λ)` the first map is **injective** and
`H³_{D_reg}(U\Z,Λ) ≅ H¹(D_reg,Λ)(−1)` (smooth divisor in `U\Z`).
`H⁴_Z(U,Λ)`: for `Z` a union of smooth curves (codim 2) meeting in points, MV for supports gives
`⊕_i H⁰(Z_i,Λ)(−2)` (checked on `{z=0,xyz=0}⊂ℂ³`: `H⁴_Z=ℤ³` by PD on `ℂ³\Z = ℂ²×ℂ* ⊔ ℂ*×(ℂ∖2pts)`). Isolated
points (codim 3) contribute `H^{k−6}(pt)=0` in degrees 3,4. For a non-lci curve (cusp) the local computation still
gives `ℤ` per branch, so `H⁴_Z(U,Λ) ≅ H⁰(Z^{(1)},Λ)(−2)` (normalization of the codim-2 part), **torsion-free**.
Precision 1: `Z_reg` must mean the *normalized* codim-2 strata (branches separated); a point where several double
curves meet is codim 2, not 3, and contributes one copy per branch. Weight: `w = w(Λ)+4`, twist `(−2)` ✔.
Now let `u ∈ H³_{D_reg}(U\Z,Λ/n)` match `γ mod n`. Its residue `∂u` maps to `H⁴(U\Z,Λ/n)` as `∂(γ|_{U\Z})=0`,
so `∂u=0` and `u = v|_{D_reg}` for a mod-`n` **global** class `v ∈ H³_D(U,Λ/n)`. The integral global lift exists
iff `β(v)=0 ∈ H⁴_D(U,Λ)[n]` (Bockstein). In terms of an integral lift `u_int` of `u`: `∂(u_int) ∈ n·H⁴_Z` (write it
`n·r`), and a global integral lift exists iff `r ∈ n·im(∂)` together with `β(u)=0` in `H⁴_{D_reg}(U\Z,Λ)[n]`.
* If `H⁰(Z_reg,Λ_Q)=0` then `H⁴_Z(U,Λ)=0` (torsion-free, rationally zero), so `∂=0` and **every** integral class on
  the smooth stratum is the restriction of a unique global class: automatic saturation. ✔ (0723 claim holds.)
* If `H⁰(Z_reg,Λ_Q)≠0` the correction is a genuine condition; it can fail. So the answer to "can it always be
  corrected" is **no in general, yes under the invariant-free condition**, which must be checked per support (a
  singular stratum lying where `Λ` has small monodromy violates it).

## What remains (exact statement)
1. (b, even `n`) Decide whether, for `n=2^k` and a swap-stabilized same-colour stratum, the mod-`n` support class
   with odd double residue lies in `im δ_n`. If not, `Sat L′/L′` has an unbounded 2-primary part at level covers.
2. (d) Produce, for an actual modular support `D` with `Sing D ≠ ∅`, the vanishing `H⁰((Sing D)^{(1)}_reg,Λ_Q)=0`,
   or show the residue image `im ∂ ⊂ H⁴_Z(U,Λ)` is `n`-saturated for unbounded odd `n`.
3. (c) No fixed-denominator obstruction remains for odd `n`; the criterion is REDUCED to the existence of integral
   global support lifts of `γ mod n` (the input named in 0653 §7 / 0723 §2), unchanged.

Labels: (a) PROVED-PAPER; (b) odd `n` PROVED-PAPER modulo INPUT I1 (affine Lefschetz `π₁`-iso for smooth ample
hypersurface sections of the affine `V`), even `n` OPEN; (c) PROVED-PAPER; (d) PROVED-PAPER with Precision 1.
No Lean, no git writes; one file written.
