import GSTProjectiveOverC
import GSTBlockPairLetterFiberRows

/-!
# R8-H01 — THE ℙ¹ PRIME-PAIR LAW, MINT ONE: THE DESCENT EXTRACTION (route H01)

**THE FROZEN TARGET** (verbatim, landing-identical, certified by
`strike-drops/R8-H06/SEAM-VERDICT.md` §1; the landing copy is
`hc-repo/GSTBlockPairLetterFiberRows.lean:442-453`, namespace
`GSTBlockPairLetterFiberRows`, zero drift against the R6-B21 drop):

```lean
def ProjectiveLinePrimePair (Q : ProjectiveSpectrum (ProjectiveGrading 1)) :
    Prop :=
  ∀ I : Ideal (MvPolynomial (Fin 2) ℂ), I.IsPrime →
    I ≤ Q.asHomogeneousIdeal.toIdeal →
    I = ⊥ ∨ I = Q.asHomogeneousIdeal.toIdeal
```

## The route (verdict §4-§5): the seam = (a) + (b) + (c)

The corpus owns the descent ENGINE (`GSTFiniteLinePointAlgebra.lean:979`,
`no_intermediate_pointAt`): it transports a line-world point through the
surjective block retraction and runs an ELEMENTARY DESCENT at the principal
ideal `(X₁)` of `MvPolynomial (Fin 2) ℂ` — divisibility from containment,
the primality push, the degree-bound induction.  No Krull-height machinery.
But the engine is never EXTRACTED as a ℙ¹-level law (verdict blade D1), and
the seam needs three deltas:

* (a) the ℙ¹ point classification — every point-prime is `⊥` or the
  principal prime of a linear form;
* (b) the descent generalization `(X₁) → (ℓ)` for arbitrary linear `ℓ`;
* (c) the bare-ideal disjunctive packaging at EVERY `Q`.

## What THIS drop mints (complete, corpus-spine-only)

1. `prime_le_span_X_one` — blade (b) at the corpus's own principal ideal:
   every prime below `(X₁)` is `⊥` or `(X₁)` itself.  The proof body is the
   corpus descent (`GSTFiniteLinePointAlgebra.lean:1113-1179`) respelled
   verbatim at ℙ¹ level: the `Finsupp.single` degree-shift receipt, the
   `totalDegree` induction, the primality push — no transport scaffolding,
   no new receipts beyond the pinned span/dvd lemmas the corpus already
   exercises at :1111/:1153/:1163.
2. `projectiveLinePrimePair_of_bot` — the generic-point case (verdict §2
   case 4): at a bottom point-prime the seam is trivially true
   (`le_bot_iff`).
3. `projectiveLinePrimePair_of_span_X_one` — the closed-instance packaging:
   the seam holds unconditionally at every `Q` whose ideal is `(X₁)`.
4. `projectiveLinePrimePair_of_bot_or_span_X_one` — the unified sub-theorem.
5. `ProjectiveLinePointClassified` — the remaining seam (a) PINNED as a
   named interface (a `def`, no proof obligation carried here): every
   point-prime of `ℙ¹` is `⊥` or the principal prime of a nonzero linear
   form `a·X₀ + b·X₁`.

## The honest remaining seam

The universal mint `theorem projectiveLinePrimePair (Q :
ProjectiveSpectrum (ProjectiveGrading 1)) : ProjectiveLinePrimePair Q`
still needs (a) the classification theorem at `ProjectiveLinePointClassified`
and (b) the `(X₁) → (ℓ)` descent transport.  See `.NOTES.md` for the exact
receipt landscape (the pin's `totalDegree_mul` is the `≤`-form only —
`MvPolynomial_Degrees.lean:503` — degree additivity over a domain is NOT in
the pin, which is exactly why the corpus hand-rolled the `Finsupp.single`
shift and why blade (b) is the transport's job).  Zero banned tokens; repo
untouched.
-/

noncomputable section

open MvPolynomial
open GSTProjectiveOverC
open GSTBlockPairLetterFiberRows

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GSTProjectiveLinePrimePair

/-! ## §1 The ℙ¹ descent engine, extracted at the closed-point prime `(X₁)`

The corpus descent (`no_intermediate_pointAt`,
`GSTFiniteLinePointAlgebra.lean:979-1180`) proves `False` for a strict chain
of line-world points by transporting to `MvPolynomial (Fin 2) ℂ` and killing
the transported prime at `(X₁)`.  Stripping the transport scaffolding
(:993-1112 — the retraction, the primality transfer, the nonzero/strictness
bookkeeping) leaves a self-contained ℙ¹ law, extracted here VERBATIM: a
prime ideal contained in the principal prime `(X₁)` is `⊥` or `(X₁)`.  The
dichotomy blade (`Ideal.span_singleton_le_iff_mem`) replaces the corpus's
strictness bookkeeping — a by-cases on `X₁ ∈ I` is exactly what the strict
chain encoded. -/

/-- **THE ℙ¹ DESCENT DICHOTOMY AT `(X₁)`** — a prime ideal of
`ℂ[X₀, X₁]` contained in the principal ideal `(X₁)` is bottom or `(X₁)`
itself.  This is the corpus's elementary descent, extracted at ℙ¹ level:
the mathematical core of `no_intermediate_pointAt`
(`GSTFiniteLinePointAlgebra.lean:979`) with its line-world transport
removed.  Route: if `X₁ ∈ I` then `(X₁) ≤ I` and the containment is an
equality; if `X₁ ∉ I`, then every `f ∈ I` is `X₁ · g` (containment is
divisibility), primality of `I` pushes the product into `g`, and the
`totalDegree`-shift receipt (multiplication by `X₁` raises the total
degree by one) grounds the induction: `I = ⊥`. -/
theorem prime_le_span_X_one {I : Ideal (MvPolynomial (Fin 2) ℂ)}
    (hI : I.IsPrime)
    (hle : I ≤ Ideal.span {(X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)}) :
    I = ⊥ ∨ I = Ideal.span {(X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)} := by
  by_cases hX1 : (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ) ∈ I
  · -- the dichotomy blade: the generator is in, so the span is below.
    refine Or.inr (le_antisymm hle ?_)
    exact Ideal.span_singleton_le_iff_mem.mpr hX1
  · -- THE DESCENT (corpus body, `GSTFiniteLinePointAlgebra.lean:1113-1179`).
    refine Or.inl ?_
    -- THE DEGREE-SHIFT RECEIPT (verbatim :1113-1144): multiplying by the
    -- second variable raises the total degree by one (the support shifts
    -- through the monomial factor).
    have hge : ∀ g : MvPolynomial (Fin 2) ℂ, g ≠ 0 →
        MvPolynomial.totalDegree g + 1 ≤
          MvPolynomial.totalDegree ((X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ) * g) := by
      intro g hg
      have hsupp : (MvPolynomial.support g).Nonempty := by
        rw [MvPolynomial.support_nonempty]
        exact hg
      obtain ⟨t, ht, htsup⟩ := Finset.exists_mem_eq_sup
        (MvPolynomial.support g) hsupp
        (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e :
          (Fin 2 →₀ ℕ) → ℕ)
      have hmem : (Finsupp.single (⟨1, by omega⟩ : Fin 2) 1 + t) ∈
          MvPolynomial.support ((X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ) * g) := by
        rw [MvPolynomial.mem_support_iff,
          show (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ) =
            MvPolynomial.monomial (Finsupp.single (⟨1, by omega⟩ : Fin 2) 1) 1 from rfl,
          MvPolynomial.coeff_monomial_mul, one_mul]
        exact (MvPolynomial.mem_support_iff.mp ht)
      have hwt : (Finsupp.single (⟨1, by omega⟩ : Fin 2) 1 + t).sum (fun _ e => e) =
          t.sum (fun _ e => e) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index]
        · omega
        · rfl
      rw [show MvPolynomial.totalDegree g = t.sum (fun _ e => e) from htsup]
      calc t.sum (fun _ e => e) + 1 =
            (Finsupp.single (⟨1, by omega⟩ : Fin 2) 1 + t).sum (fun _ e => e) := hwt.symm
        _ ≤ MvPolynomial.totalDegree
              ((X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ) * g) :=
              MvPolynomial.le_totalDegree hmem
    -- THE ELEMENTARY DESCENT (verbatim engine, :1145-1179): every element
    -- of I is zero — divisibility from containment, the primality push,
    -- and the degree-bound induction.
    have hkill : ∀ n : ℕ, ∀ f : MvPolynomial (Fin 2) ℂ,
        MvPolynomial.totalDegree f ≤ n → f ∈ I → f = 0 := by
      intro n
      induction n with
      | zero =>
          intro f hfD hmem
          obtain ⟨g, hgf⟩ :=
            (Ideal.mem_span_singleton.mp (hle hmem) :
              (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ) ∣ f)
          by_cases hg0 : g = 0
          · rw [hgf, hg0, mul_zero]
          · exfalso
            have h1 := hge g hg0
            rw [← hgf] at h1
            omega
      | succ m ih =>
          intro f hfD hmem
          obtain ⟨g, hgf⟩ :=
            (Ideal.mem_span_singleton.mp (hle hmem) :
              (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ) ∣ f)
          have hmem' : (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ) * g ∈ I := by
            rw [← hgf]; exact hmem
          rcases hI.mem_or_mem hmem' with h1 | h2
          · exact absurd h1 hX1
          · by_cases hg0 : g = 0
            · rw [hgf, hg0, mul_zero]
            · rw [hgf, ih g (by
                have h1 := hge g hg0
                rw [← hgf] at h1
                omega) h2, mul_zero]
    refine (Submodule.eq_bot_iff _).mpr ?_
    intro f hmem
    exact hkill (MvPolynomial.totalDegree f) f (Nat.le_refl _) hmem

/-! ## §2 The packaging — the seam discharged at the classified points -/

/-- **THE SEAM AT THE GENERIC POINT.**  If the point-prime is bottom, the
seam is trivially true: `I ≤ ⊥` forces `I = ⊥` (`le_bot_iff`).  This is the
verdict §2 case 4 — the seam is TRIVIALLY TRUE at the generic point of
`Proj (ProjectiveGrading 1)`. -/
theorem projectiveLinePrimePair_of_bot
    (Q : ProjectiveSpectrum (ProjectiveGrading 1))
    (hbot : Q.asHomogeneousIdeal.toIdeal = ⊥) :
    GSTBlockPairLetterFiberRows.ProjectiveLinePrimePair Q := by
  intro I hI hle
  refine Or.inl ?_
  have hIbot : I ≤ (⊥ : Ideal (MvPolynomial (Fin 2) ℂ)) := by
    rw [← hbot]; exact hle
  exact le_bot_iff.mp hIbot

/-- **THE SEAM AT THE CLOSED-POINT PRIME `(X₁)`.**  If the point-prime is
the principal ideal `(X₁)`, the seam is the §1 descent, verbatim shape:
every prime below is bottom or the point-prime itself.  This is the
consumer-relevant instance: the off-line block-pair section's image ideal
is `(X₁)` by `hmapclosed` (`GSTFiniteLinePointAlgebra.lean:1044-1046`). -/
theorem projectiveLinePrimePair_of_span_X_one
    (Q : ProjectiveSpectrum (ProjectiveGrading 1))
    (hspan : Q.asHomogeneousIdeal.toIdeal =
      Ideal.span {(X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)}) :
    GSTBlockPairLetterFiberRows.ProjectiveLinePrimePair Q := by
  intro I hI hle
  rw [hspan] at hle ⊢
  exact prime_le_span_X_one hI hle

/-- **THE UNIFIED SUB-THEOREM.**  The seam holds unconditionally at every
`Q` whose point-prime is bottom or `(X₁)` — the generic point and the
corpus's own closed-point prime.  Together with the remaining
classification seam (§3) this is the full kill; without it, this is the
strongest complete sub-theorem of the frozen statement. -/
theorem projectiveLinePrimePair_of_bot_or_span_X_one
    (Q : ProjectiveSpectrum (ProjectiveGrading 1))
    (h : Q.asHomogeneousIdeal.toIdeal = ⊥ ∨
      Q.asHomogeneousIdeal.toIdeal =
        Ideal.span {(X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)}) :
    GSTBlockPairLetterFiberRows.ProjectiveLinePrimePair Q := by
  rcases h with hbot | hspan
  · exact projectiveLinePrimePair_of_bot Q hbot
  · exact projectiveLinePrimePair_of_span_X_one Q hspan

/-! ## §3 The remaining seam (verdict blade (a)+(b)), pinned as an interface

The frozen seam at EVERY `Q` reduces to the ℙ¹ point classification below
plus the `(X₁) → (ℓ)` descent transport.  This file pins the
classification's exact target shape as a named `Prop` and discharges its
two `X₁`-instances; the universal classification theorem and the linear
descent transport are the named remaining seam.  See `.NOTES.md`. -/

/-- **THE ℙ¹ POINT CLASSIFICATION — the remaining seam's exact target
shape** (verdict blade (a), `SEAM-VERDICT.md` §2.5): every point-prime of
`Proj (ProjectiveGrading 1)` is bottom, or the principal ideal of a
nonzero linear form `a·X₀ + b·X₁` (over algebraically closed `ℂ`, the
homogeneous point-primes are exactly `⊥`, the linear-form principal
primes, and the excluded irrelevant ideal).  NOT PROVED HERE — this is
the honest remaining content of the kill; `prime_le_span_X_one` above is
the `(a, b) = (0, 1)` instance of the descent blade (b), and
`projectiveLinePrimePair_of_bot_or_span_X_one` is the packaging this
classification feeds. -/
def ProjectiveLinePointClassified
    (Q : ProjectiveSpectrum (ProjectiveGrading 1)) : Prop :=
  Q.asHomogeneousIdeal.toIdeal = ⊥ ∨
    ∃ (a b : ℂ), (a ≠ 0 ∨ b ≠ 0) ∧
      Q.asHomogeneousIdeal.toIdeal = Ideal.span
        {C a * (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ) +
         C b * (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)}

end GSTProjectiveLinePrimePair

end -- noncomputable section
