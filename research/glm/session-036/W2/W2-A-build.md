# W2-A-BUILD — `GSTNativeForcedTwoCutAlgebra.lean`: three cycles from one prefix (BUILDER side)
Source (read-only): `repos/HC-PROOF/GSTNativeForcedTwoCutAlgebra.lean`, 237 lines, at base `ed3f1f9f` (file unchanged at HEAD `91c5e87a`).
Labels: **[OWNER]** = verbatim/paraphrase of that file. **[GLM]** = my proposal, not the owner's. Nothing below is an owner statement unless tagged.
Test status [GLM]: (a) Lean NOT compiled — the sandbox has no Lean toolchain and no Mathlib, and a full Mathlib cache was judged unsafe to download into the 7.5 G free (W1-2's attempt filled the disk). Every `MvPolynomial.*`, `Ideal.*` and `Finsupp.*` name used in `glm/lean/GLMPairA.lean` was instead read in the pinned Mathlib source (rev `51e6992e…`, `lake-manifest.json`) at the quoted statement (the remaining names are Lean-core or seen in use there); residual risk is `simp` behaviour (`![…]` indexing, `simp at hz`), `Fin 2` decidability and instance resolution, which only the kernel settles. (b) Exact arithmetic: 20/20 checks pass in `/tmp/glmw2a/check_reduction.py` (sympy Gröbner bases, my script, not repo code).

## 1. The operation and its exact type [OWNER, verbatim]
```lean
229│noncomputable def quadCRT (x a u:Fin n→R) (hu:∀ i,(2*a i)*u i=1) :
230│    (R⧸quadIdeal x a) ≃+* ∀ s:Fin n→Bool,R⧸signIdeal x a s :=
231│  (Ideal.quotEquivOfEq (split_quadIdeal x a u hu)).trans
232│    (Ideal.quotientInfRingEquivPiQuotient _ (signIdeals_coprime x a u hu))
150│def quadIdeal (x a:Fin n→R) : Ideal R := Ideal.span (Set.range fun i=>x i*x i-a i*a i)          -- :150-151
153│def signIdeal (x a:Fin n→R) (s:Fin n→Bool) : Ideal R :=
154│  Ideal.span (Set.range fun i=>x i-(if s i then a i else -a i))
156│theorem split_quadIdeal (x a u:Fin n→R) (hu:∀ i,(2*a i)*u i=1) : quadIdeal x a = ⨅ s:Fin n→Bool, signIdeal x a s
211│theorem signIdeals_coprime (x a u:Fin n→R) (hu:∀ i,(2*a i)*u i=1) :
212│    Pairwise (fun s t : Fin n→Bool => IsCoprime (signIdeal x a s) (signIdeal x a t))
 11│noncomputable def residuals (a : Fin n → K) (r : Fin n → R) : Fin n → R :=
 12│  fun i => ∑ j, algebraMap K R (a j ^ (i:ℕ)) * r j
 14│theorem residual_ideal_eq (a : Fin n → K) (ha : Function.Injective a) (r : Fin n → R) :
 15│    Ideal.span (Set.range (residuals a r)) = Ideal.span (Set.range r)
 77│def signPacket (x a u : Fin n → R) (s : Fin n → Bool) : R := ∏ i, signFactor (x i) (a i) (u i) (s i)
100│theorem packet_sum (x a u : Fin n→R) : (∑ s:Fin n→Bool, signPacket x a u s)=1
```
Context: `variable {R : Type*} [CommRing R] {n : ℕ}` (:148, :45); imports are Mathlib only (:1-5); the file is two namespaces with the same name (:6, :144-146). `#print axioms` receipts at :135-142, :234-236.
[GLM reading] `quadCRT` is THE forced-two cut algebra operation: a ring isomorphism from the quotient by the "quad" prefix ideal `⟨x_i² − a_i²⟩` onto the product over the 2ⁿ sign patterns `s` of the quotients by the "cut" ideals `⟨x_i − (±a_i)⟩`. "Two" = the two signs per index. `hu` (:229) forces every `a i` to be a UNIT of R. No scheme, cycle, cohomology group or class appears in any type (:9-10, :148).

## 2. Tested reduction [GLM proposal]: the cubic prefix F = (x² − 1)·y in ℚ[x,y]
Instance of the owner's data at n = 1 in R = ℚ[x,y]: `x 0 := x`, `a 0 := 1`, `u 0 := 1/2` (check `(2·1)·½ = 1`).
OWNER objects at this instance [GLM hand instantiation, not an owner statement]:
`quadIdeal = ⟨x² − 1⟩`, `signIdeal (fun _ => true) = ⟨x − 1⟩`, `signIdeal (fun _ => false) = ⟨x + 1⟩`,
`split_quadIdeal : ⟨x² − 1⟩ = ⟨x − 1⟩ ⊓ ⟨x + 1⟩`, `signIdeals_coprime : 1 = ½(x + 1) − ½(x − 1)`, `quadCRT : ℚ[x,y]/⟨x²−1⟩ ≃ ℚ[x,y]/⟨x−1⟩ × ℚ[x,y]/⟨x+1⟩`.
GLM extension (not in the owner's file): the prefix is the quad part TIMES a residual factor.
F := x²·y − y = (x − 1)(x + 1)·y (cubic, reduced). Three component ideals and their cycles on X = ℙ² (homogenise x = X/Z, y = Y/Z; F^h = (X − Z)(X + Z)Y):

| # | role | ideal in ℚ[x,y] | generator | projective closure | class in Cl(ℙ²) ≅ ℤ·[H] |
|---|---|---|---|---|---|
| Z₁ | forced, sign + | ⟨x − 1⟩ | line 1 | L₊ : X = Z | 1·[H] |
| Z₂ | forced, sign − | ⟨x + 1⟩ | line (-1) | L₋ : X = −Z | 1·[H] |
| Z₃ | residual | ⟨y⟩ | y | L_res : Y = 0 | 1·[H] |
| — | prefix | ⟨F⟩ = ⟨x−1⟩·⟨x+1⟩·⟨y⟩ (checked) | prefix | V(F^h), degree 3 | 3·[H] = [Z₁]+[Z₂]+[Z₃] |

Hand computation (all checked exactly):
* Forced pair: comaximal in the chart, `⟨x−1⟩ + ⟨x+1⟩ = ⟨1⟩`, `⟨x−1⟩ ∩ ⟨x+1⟩ = ⟨x²−1⟩`.
* Residual vs forced: NOT comaximal. `⟨x−1⟩ + ⟨y⟩ = ⟨x−1, y⟩` (Gröbner basis `[x−1, y]`, the point (1,0)); `⟨x+1⟩ + ⟨y⟩ = ⟨x+1, y⟩` (the point (−1,0)). Reason: Bezout — in ℙ² the triangle has L₊∩L_res = [1:0:1], L₋∩L_res = [−1:0:1], L₊∩L₋ = [0:1:0]. The forced pair is comaximal only because it meets at Z = 0, outside the chart: in the homogeneous ring `⟨X−Z⟩ + ⟨X+Z⟩ ≠ ⟨1⟩` (checked).
* Still `⟨x−1⟩ ∩ ⟨x+1⟩ ∩ ⟨y⟩ = ⟨F⟩` (checked by elimination): the three generators are coprime as ELEMENTS without being comaximal as IDEALS.
* Class collapse [GLM, hand]: Cl(ℙ²) ≅ ℤ by degree, so [Z₁] = [Z₂] = [Z₃] = [H] — the three classes are EQUAL, not merely dependent. Three distinct curves (the ideals are pairwise distinct) carry the same class. Independence is impossible on ℙ² for ANY prefix: Cl(ℙ²) ⊗ ℚ has dimension 1. A base with Picard number ≥ 3 is needed for three independent classes; the owner's `hu` (units) then has to be re-examined on that base (not done here).
* Contrast (checked): with the residual x = 2 (a line parallel to the forced pair), F' = (x−1)(x+1)(x−2) = x³ − 2x² − x + 2 has all three component ideals pairwise comaximal. With deg F ≤ 4, comaximality of all three forces the residual h to lie in ℚ[x] (h(±1, y) must be a y-independent constant, so h = (x²−1)k + αx + β with k a constant), i.e. a union of lines parallel to the forced pair; a residual that depends on y first appears at degree 5, e.g. h = (x²−1)y + x (h(1,y) = 1, h(−1,y) = −1).
* Owner's `residual_ideal_eq` at n = 2, nodes a = ![1, −1] (the two forced values), r = ![y(x−1), y(x+1)]: moments r₀+r₁ = 2xy, r₀−r₁ = −2y; `span{2xy, −2y} = span{y(x−1), y(x+1)} = ⟨y⟩` (checked). The theorem recovers the residual IDEAL from moment readings; it says nothing about classes and does not by itself produce the residual component — the factorization F = quad·y does.

## 3. Lean file `glm/lean/GLMPairA.lean` (Mathlib only; every declaration labelled GLM-proposed)
Ring `P := MvPolynomial (Fin 2) ℚ`; `x := X 0`, `y := X 1`, `line a := x − C a`, `residual := y`, `prefix := x^2 * y − y`; `cls p := p.totalDegree` is a GLM MODEL of the class in Cl(ℙ²) ≅ ℤ, not a class-group construction.
Proven (no `sorry`/`admit`/`native_decide`, no new assumption, no command):
`line_one`, `line_neg_one`, `prefix_factorization` (prefix = line 1 * line (-1) * residual), `prefix_ideal_eq_product` (⟨prefix⟩ = product of the three component ideals),
`line_sub_line`, `lines_coprime` (distinct lines are comaximal), `forced_coprime` (n = 1 instance of `signIdeals_coprime`), `forced_split` (⟨x−1⟩ ⊓ ⟨x+1⟩ = ⟨x²−1⟩, n = 1 instance of `split_quadIdeal`),
`eval_mul_line`, `eval_mul_residual`, `not_mem_of_eval`, `not_coprime_forced_plus_residual`, `not_coprime_forced_minus_residual`, `forced_residual_not_comaximal`, `eval_line`, `eval_residual`, `components_distinct`,
`line_one_totalDegree`, `line_neg_one_totalDegree`, `residual_totalDegree`, `sum_x2y`, `monomial_x2y`, `x2y_totalDegree`, `prefix_totalDegree` (= 3),
`cls_components` (1,1,1), `cls_prefix` (3 = 1+1+1), `cls_coincide` (the three classes coincide),
`residual_moment_span` (span{u+v, u−v} = span{u,v}, the n = 2 instance of `residual_ideal_eq`), `parallel_pairwise_coprime`.
NOT proven (stated exactly):
1. Geometric independence of the three classes — false on ℙ²; only its degree MODEL (`cls_coincide`) is kernel-level, and Cl(ℙ²) ≅ ℤ is hand-level (Mathlib has no Cl(ℙ²)).
2. That the three ideals are codimension-1 cycles on an `X : SmoothProjectiveComplexScheme`, i.e. any element of `codimensionCycles V.X 1`, or any statement about `cycleClass` or `rationalHodgeSubspace`. The file lives in an affine chart ring.
3. The passage from the chart to ℙ² (homogenisation x − 1 ↦ X − Z): the owner's `hu` forces `a i` a unit, so the owner's theorems have no homogeneous instance; `forced_coprime`/`forced_split` are affine statements.
4. `⟨x−1⟩ ∩ ⟨x+1⟩ ∩ ⟨y⟩ = ⟨F⟩` (checked by Gröbner, needs GCD-domain API; not formalised).
5. Any Hodge property: nothing here says a class is of type (1,1) or rational; `algebraic_is_hodge` is supplied by the spine field (W1-3 F7), not derived.

## 4. Flags — the wanted cycle supplied under another name (BOARD rule 5)
* F1 :229-232 `quadCRT`: "components" are the 2ⁿ sign IDEALS of an arbitrary commutative ring; the isomorphism is of quotient rings, not of cycle groups. Nothing transports it to cycles on X.
* F2 :11-12 `residuals`: "residual" = Vandermonde moments `∑ a_j^i r_j`; :14-15 is an equality of generated ideals. It is not a residual component and not a class.
* F3 :100 `packet_sum = 1` and :77-78 `signPacket`: a partition of unity in R/quadIdeal. A decomposition of 1 into idempotents is a decomposition of the QUOTIENT RING, not of a cycle or a divisor.
* F4 :46-47 `signFactor`: the "two" are the two signs of ONE forced variable. Three cycles need the residual factor, which the owner's file does not contain (GLM extension).
* F5 :211-212 `Pairwise IsCoprime`: comaximality of the sign ideals holds in the chart because parallel lines meet outside it; it does not extend to the residual (Bezout, section 2). Separation of ideals is separation of subschemes of the chart, never of cohomology classes.
* F6 Nothing in the file mentions `seed`, `licensed`, `supply`, `fold`, `cycleClass`, `Hodge` (scan of all 237 lines).

## 5. Hand-off
For a Wave that wants three INDEPENDENT native classes from one prefix: (i) choose a base with Picard number ≥ 3 and re-instantiate `quadCRT` there (units `a i` must exist in the new ring); (ii) the residual factor must be supplied — the owner's algebra only produces the 2ⁿ forced sign components; (iii) independence of classes is a statement about the class group, which this file and mine do not touch.
