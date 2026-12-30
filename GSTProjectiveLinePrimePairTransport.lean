import GSTProjectiveLinePrimePair
import GSTAmbientCoordinateSwap

/-!
# R8-H01 — THE ℙ¹ PRIME-PAIR LAW, MINT TWO: THE `(X₁) → (ℓ)` TRANSPORT

**WHICH STEP DIED, WHICH LIVES.**  Of the two named remaining seams of the
R8-H01 kill (see `GSTProjectiveLinePrimePair.NOTES.md`), THIS DROP KILLS
STEP (b) — the `(X₁) → (ℓ)` descent transport — down to ONE explicit,
purely algebraic residue: the GL₂ shear equivalence construction, pinned
below as the named interface `ProjectiveLineLinearTransport`.  Step (a) —
the ℙ¹ point classification `ProjectiveLinePointClassified` — LIVES ON as
the single remaining mathematical frontier (it needs the ℂ-linear-factor
machinery, which no corpus receipt covers).

## The route (verdict §4 blade D4(b): "transport is the honest route")

The corpus's GL twin idiom is `GSTAmbientCoordinateSwap.lean`:
`ambientRingSwap n := MvPolynomial.renameEquiv` of the index reversal — a
ℂ-algebra automorphism of the ambient homogeneous coordinate ring with
the `X`-rule `X a ↦ X (n - a)` (:163-165) — at `n = 1` the involution
`X₀ ↦ X₁, X₁ ↦ X₀` of `MvPolynomial (Fin 2) ℂ` (with
`ambientRingSwap_sq`, :179-184).  Riding it, this module mints:

1. **`prime_le_span_transport`** — the GENERAL EQUIV-TRANSPORT LAW: if the
   descent holds at `t` (`∀ prime ≤ span {t}: ⊥ or span {t}`), then it
   holds at `e t` for EVERY ℂ-algebra equivalence `e`.  The proof pulls
   the prime back along `e` (`Ideal.comap e.toRingHom I`, prime by the
   pin's `Ideal.IsPrime.comap`-style hand build), runs the module-1
   descent engine `prime_le_span_X_one` at `t`, and maps both disjuncts
   back.  No surjectivity receipts are consumed anywhere — the equiv's
   `symm` carries the map-back (`e.apply_symm_apply` /
   `e.symm_apply_apply`), which removes the binder-order hazards of
   `map_comap_of_surjective` entirely.
2. **`prime_le_span_X_zero`** — the descent at `(X₀)`, UNCONDITIONAL:
   the transport law applied at the swap `ambientRingSwap 1`, whose
   `e X₁ = X₀` is the corpus's own `X`-rule.  Together with module-1's
   `prime_le_span_X_one` the descent now covers BOTH coordinate primes.
3. **`ProjectiveLineLinearTransport`** — the named residue of step (b):
   a ℂ-algebra equivalence sending `X₁` to the general linear form
   `a·X₀ + b·X₁`.  Two instances are minted green (identity `(0,1)` and
   swap `(1,0)`); the general shear `X₀ ↦ X₀, X₁ ↦ a·X₀ + b·X₁` (b ≠ 0) /
   scaling (b = 0) is the remaining ONE-CONSTRUCTION seam — pure algebra,
   zero ideal theory.
4. **`prime_le_span_linear_of_transport`** — the descent at the general
   linear form, conditioned ONLY on `ProjectiveLineLinearTransport`:
   `hdes` from the transport law + one `rw` of the shear equation.
5. **The packaging family** — `projectiveLinePrimePair_of_span_X_zero`
   (unconditional), `projectiveLinePrimePair_of_span_linear` (shear-
   conditioned), the unified three-case sub-theorem
   `projectiveLinePrimePair_of_bot_or_span_X_one_or_span_X_zero`, and
   **THE ASSEMBLY CROWN** `projectiveLinePrimePair_of_classified_of_shears`:
   the FULL frozen seam at every `Q`, conditioned on EXACTLY the two
   named interfaces — the classification (`ProjectiveLinePointClassified`
   of module 1) and the shear family.  The universal R8-H01 mint
   `theorem projectiveLinePrimePair (Q) : ProjectiveLinePrimePair Q` is
   hence reduced to: [classification theorem] + [shear equivs] + this
   crown, verbatim intake-shape at all four B21 consumer sites.

Zero banned tokens; repo untouched; every receipt pinned file:line in
`.NOTES.md` (assembly state section).
-/

noncomputable section

open MvPolynomial
open GSTProjectiveOverC
open GSTAmbientCoordinateSwap
open GSTProjectiveLinePrimePair

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GSTProjectiveLinePrimePairTransport

/-! ## §1 The general equiv-transport law

The engine.  Pullback along the equivalence preserves primality and the
span-containment (the pulled ideal sits below `span {t}` because
`e.symm` maps the divisibility witness back through `map_mul`); the
descent runs at `t`; the two disjuncts map back through the equivalence
itself — bottom by `Submodule.eq_bot_iff` (every element pulls to `0`),
top by the generator membership `span_singleton_le_iff_mem`. -/

/-- **THE EQUIV-TRANSPORT LAW FOR THE DESCENT.**  If every prime ideal
below `span {t}` is bottom or `span {t}` itself, then the same holds at
`span {e t}` for every ℂ-algebra equivalence `e` of `MvPolynomial (Fin 2) ℂ`.
This is the `(X₁) → (ℓ)` transport blade of the verdict (§4 D4(b)):
instantiated at the corpus's coordinate swap it moves the descent between
the two coordinate primes; instantiated at a GL₂ shear it moves the
descent to every linear-form prime. -/
theorem prime_le_span_transport
    (e : (MvPolynomial (Fin 2) ℂ) ≃ₐ[ℂ] (MvPolynomial (Fin 2) ℂ))
    (t : MvPolynomial (Fin 2) ℂ)
    (hdescent : ∀ I : Ideal (MvPolynomial (Fin 2) ℂ), I.IsPrime →
      I ≤ Ideal.span {t} →
      I = ⊥ ∨ I = Ideal.span {t}) :
    ∀ I : Ideal (MvPolynomial (Fin 2) ℂ), I.IsPrime →
      I ≤ Ideal.span {e t} →
      I = ⊥ ∨ I = Ideal.span {e t} := by
  intro I hI hle
  -- THE PULLED PRIME (the corpus's direct two-obligation primality build,
  -- `GSTFiniteLinePointAlgebra.lean:996-1027`, at the comap).
  have hI' : (Ideal.comap e.toRingHom I).IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : MvPolynomial (Fin 2) ℂ) ∈ Ideal.comap e.toRingHom I := by
        rw [htop]; trivial
      have h2 : e.toRingHom (1 : MvPolynomial (Fin 2) ℂ) ∈ I :=
        Ideal.mem_comap.mp h1
      rw [map_one] at h2
      exact hI.ne_top' ((Ideal.eq_top_iff_one _).mpr h2)
    · intro x y hxy
      have hxy' : e.toRingHom (x * y) ∈ I := Ideal.mem_comap.mp hxy
      rw [map_mul] at hxy'
      rcases hI.mem_or_mem hxy' with h | h
      · exact Or.inl (Ideal.mem_comap.mpr h)
      · exact Or.inr (Ideal.mem_comap.mpr h)
  -- THE PULLED IDEAL LIVES BELOW `span {t}`: containment is divisibility,
  -- and `e.symm` carries the divisibility witness back through `map_mul`.
  have hcomap_le : Ideal.comap e.toRingHom I ≤ Ideal.span {t} := by
    intro f hf
    have hf1 : e.toRingHom f ∈ I := Ideal.mem_comap.mp hf
    obtain ⟨c, hc⟩ :=
      (Ideal.mem_span_singleton.mp (hle hf1) : e t ∣ e.toRingHom f)
    have hf2 : f = t * e.symm c := by
      calc f = e.symm (e.toRingHom f) := (e.symm_apply_apply f).symm
        _ = e.symm (e t * c) := by rw [hc]
        _ = e.symm (e t) * e.symm c := by rw [map_mul]
        _ = t * e.symm c := by rw [e.symm_apply_apply t]
    exact Ideal.mem_span_singleton.mpr ⟨e.symm c, hf2⟩
  -- THE DESCENT AT `t`, THEN THE TWO MAP-BACKS.
  rcases hdescent (Ideal.comap e.toRingHom I) hI' hcomap_le with hbot | htop
  · refine Or.inl ?_
    refine (Submodule.eq_bot_iff _).mpr ?_
    intro f0 hf0
    have hmem : e.symm f0 ∈ Ideal.comap e.toRingHom I := by
      refine Ideal.mem_comap.mpr ?_
      have h3 : e.toRingHom (e.symm f0) = f0 := e.apply_symm_apply f0
      rw [h3]
      exact hf0
    rw [hbot] at hmem
    have h0 : e.symm f0 = 0 := (Submodule.mem_bot _).mp hmem
    calc f0 = e (e.symm f0) := (e.apply_symm_apply f0).symm
      _ = (0 : MvPolynomial (Fin 2) ℂ) := by rw [h0, map_zero]
  · refine Or.inr (le_antisymm hle ?_)
    have htmem : t ∈ Ideal.comap e.toRingHom I := by
      rw [htop]
      exact Ideal.subset_span (Set.mem_singleton t)
    have het : e.toRingHom t ∈ I := Ideal.mem_comap.mp htmem
    rw [Ideal.span_singleton_le_iff_mem]
    exact het

/-! ## §2 The descent at the second coordinate prime — UNCONDITIONAL

The corpus's coordinate swap `ambientRingSwap 1` (the
`GSTAmbientCoordinateSwap` §2 reversal, an `MvPolynomial.renameEquiv`)
exchanges the two variables; the transport law moves module-1's descent
from `(X₁)` to `(X₀)`. -/

/-- **THE DESCENT DICHOTOMY AT `(X₀)`** — a prime ideal of
`ℂ[X₀, X₁]` contained in the principal ideal `(X₀)` is bottom or `(X₀)`
itself.  Unconditional: module-1's descent at `(X₁)`, transported along
the corpus's coordinate swap (`ambientRingSwap 1`, whose `X`-rule
`X a ↦ X (n - a)` sends `X₁ ↦ X₀`). -/
theorem prime_le_span_X_zero {I : Ideal (MvPolynomial (Fin 2) ℂ)}
    (hI : I.IsPrime)
    (hle : I ≤ Ideal.span {(X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ)}) :
    I = ⊥ ∨ I = Ideal.span {(X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ)} := by
  have hdes : ∀ I : Ideal (MvPolynomial (Fin 2) ℂ), I.IsPrime →
      I ≤ Ideal.span {ambientRingSwap 1 (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)} →
      I = ⊥ ∨ I = Ideal.span {ambientRingSwap 1 (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)} :=
    prime_le_span_transport (ambientRingSwap 1) (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)
      (fun _ hp hle => prime_le_span_X_one hp hle)
  have hX : (ambientRingSwap 1) ((X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)) =
      (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ) :=
    ambientRingSwap_X 1 ⟨1, by omega⟩
  rw [hX] at hdes
  exact hdes I hI hle

/-! ## §3 The named transport residue — the GL₂ shear interface

Step (b)'s remaining content, isolated as ONE construction: a ℂ-algebra
equivalence of `MvPolynomial (Fin 2) ℂ` sending `X₁` to the general
linear form `a·X₀ + b·X₁`.  Everything else about the linear descent is
DONE (§4).  Two instances are green below (identity, swap); the shear
itself (b ≠ 0: `X₀ ↦ X₀`, `X₁ ↦ a·X₀ + b·X₁`, matrix `[[1, a], [0, b]]`;
b = 0: the scaling `X₀ ↦ a·X₀`, `X₁ ↦ X₁`) is the open construction. -/

/-- **THE GL₂ SHEAR INTERFACE** — the named residue of the transport
blade (b): a ℂ-algebra equivalence carrying `X₁` to the linear form
`a·X₀ + b·X₁` (the spelling is frozen to the classification seam
`ProjectiveLinePointClassified` of module 1).  Given this — for the
`(a, b)` the classification produces — the FULL frozen seam follows from
the assembly crown below. -/
def ProjectiveLineLinearTransport (a b : ℂ) : Prop :=
  ∃ e : (MvPolynomial (Fin 2) ℂ) ≃ₐ[ℂ] (MvPolynomial (Fin 2) ℂ),
    e ((X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)) =
      C a * (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ) +
      C b * (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)

/-- **THE IDENTITY INSTANCE** — `(a, b) = (0, 1)`: the identity
equivalence transports `X₁` to `X₁`. -/
theorem projectiveLineLinearTransport_zero_one :
    ProjectiveLineLinearTransport 0 1 := by
  refine ⟨(AlgEquiv.refl :
    (MvPolynomial (Fin 2) ℂ) ≃ₐ[ℂ] (MvPolynomial (Fin 2) ℂ)), ?_⟩
  have hrw : ((AlgEquiv.refl :
      (MvPolynomial (Fin 2) ℂ) ≃ₐ[ℂ] (MvPolynomial (Fin 2) ℂ)))
      ((X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)) =
      (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ) := rfl
  rw [hrw]
  simp

/-- **THE SWAP INSTANCE** — `(a, b) = (1, 0)`: the corpus's coordinate
swap transports `X₁` to `X₀` (the `X`-rule `ambientRingSwap_X`). -/
theorem projectiveLineLinearTransport_one_zero :
    ProjectiveLineLinearTransport 1 0 := by
  refine ⟨ambientRingSwap 1, ?_⟩
  have hX : (ambientRingSwap 1) ((X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)) =
      (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ) :=
    ambientRingSwap_X 1 ⟨1, by omega⟩
  rw [hX]
  simp

/-! ## §4 The descent at the general linear form — shear-conditioned -/

/-- **THE LINEAR DESCENT, CONDITIONED ON THE SHEAR ONLY.**  For every
`(a, b)` with the GL₂ shear interface `ProjectiveLineLinearTransport a b`,
the descent dichotomy holds at the linear-form prime
`(a·X₀ + b·X₁)`: a prime ideal contained there is bottom or the
linear-form prime itself.  Proof: the transport law at the shear
equivalence + module-1's descent at `X₁`, reshaped by the shear
equation — no other content. -/
theorem prime_le_span_linear_of_transport (a b : ℂ)
    (hshear : ProjectiveLineLinearTransport a b) :
    ∀ I : Ideal (MvPolynomial (Fin 2) ℂ), I.IsPrime →
      I ≤ Ideal.span {C a * (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ) +
          C b * (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)} →
      I = ⊥ ∨ I = Ideal.span {C a * (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ) +
          C b * (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)} := by
  obtain ⟨e, he⟩ := hshear
  have hdes : ∀ I : Ideal (MvPolynomial (Fin 2) ℂ), I.IsPrime →
      I ≤ Ideal.span {e ((X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ))} →
      I = ⊥ ∨ I = Ideal.span {e ((X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ))} :=
    prime_le_span_transport e (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)
      (fun _ hp hle => prime_le_span_X_one hp hle)
  rw [he] at hdes
  exact hdes

/-! ## §5 The packaging — the frozen seam shape at the covered points -/

/-- **THE SEAM AT THE SECOND COORDINATE PRIME `(X₀)`** — twin of
module-1's `projectiveLinePrimePair_of_span_X_one`: the seam holds
unconditionally at every `Q` whose ideal is `(X₀)`. -/
theorem projectiveLinePrimePair_of_span_X_zero
    (Q : ProjectiveSpectrum (ProjectiveGrading 1))
    (hspan : Q.asHomogeneousIdeal.toIdeal =
      Ideal.span {(X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ)}) :
    GSTBlockPairLetterFiberRows.ProjectiveLinePrimePair Q := by
  intro I hI hle
  rw [hspan] at hle ⊢
  exact prime_le_span_X_zero hI hle

/-- **THE SEAM AT A LINEAR-FORM PRIME** — the seam holds at every `Q`
whose ideal is a linear-form principal prime, given the shear interface
for that `(a, b)`. -/
theorem projectiveLinePrimePair_of_span_linear
    (Q : ProjectiveSpectrum (ProjectiveGrading 1)) (a b : ℂ)
    (hshear : ProjectiveLineLinearTransport a b)
    (hspan : Q.asHomogeneousIdeal.toIdeal = Ideal.span
      {C a * (X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ) +
       C b * (X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)}) :
    GSTBlockPairLetterFiberRows.ProjectiveLinePrimePair Q := by
  intro I hI hle
  rw [hspan] at hle ⊢
  exact prime_le_span_linear_of_transport a b hshear I hI hle

/-- **THE UNIFIED THREE-CASE SUB-THEOREM** — the seam holds
unconditionally at every `Q` whose point-prime is bottom, `(X₁)`, or
`(X₀)`: the generic point plus BOTH corpus coordinate closed-point
primes. -/
theorem projectiveLinePrimePair_of_bot_or_span_X_one_or_span_X_zero
    (Q : ProjectiveSpectrum (ProjectiveGrading 1))
    (h : Q.asHomogeneousIdeal.toIdeal = ⊥ ∨
      Q.asHomogeneousIdeal.toIdeal =
        Ideal.span {(X ⟨1, by omega⟩ : MvPolynomial (Fin 2) ℂ)} ∨
      Q.asHomogeneousIdeal.toIdeal =
        Ideal.span {(X ⟨0, by omega⟩ : MvPolynomial (Fin 2) ℂ)}) :
    GSTBlockPairLetterFiberRows.ProjectiveLinePrimePair Q := by
  rcases h with hbot | hone | hzero
  · exact GSTProjectiveLinePrimePair.projectiveLinePrimePair_of_bot Q hbot
  · exact GSTProjectiveLinePrimePair.projectiveLinePrimePair_of_span_X_one Q hone
  · exact projectiveLinePrimePair_of_span_X_zero Q hzero

/-! ## §6 The assembly crown — the full frozen seam under the two named
interfaces

The universal R8-H01 target — `theorem projectiveLinePrimePair (Q :
ProjectiveSpectrum (ProjectiveGrading 1)) : ProjectiveLinePrimePair Q`
— reduces to EXACTLY two remaining mints: the classification theorem at
`ProjectiveLinePointClassified` (module 1's named seam (a)) and the GL₂
shear family at `ProjectiveLineLinearTransport` (this module's named
residue of (b)).  Everything downstream — the disjunctive packaging, the
bare-ideal quantifier shape, the `.toIdeal` spelling — is landed HERE and
in module 1, verbatim to the frozen def. -/

/-- **THE ASSEMBLY CROWN.**  The full frozen seam at every
`Q : ProjectiveSpectrum (ProjectiveGrading 1)`, given the two named
interfaces: the point classification (`ProjectiveLinePointClassified`,
module 1) and the GL₂ shear family (`ProjectiveLineLinearTransport`,
this module).  The generic-point disjunct fires module-1's trivial case;
the linear disjunct fires §5's shear-conditioned packaging.  With the
classification theorem and the shear equivs minted, the universal
`projectiveLinePrimePair (Q)` IS this theorem — zero further glue, the
four B21 consumer sites (:483, :642, :705-723, :729-744) intake it
verbatim. -/
theorem projectiveLinePrimePair_of_classified_of_shears
    (Q : ProjectiveSpectrum (ProjectiveGrading 1))
    (hclass : GSTProjectiveLinePrimePair.ProjectiveLinePointClassified Q)
    (hshears : ∀ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) → ProjectiveLineLinearTransport a b) :
    GSTBlockPairLetterFiberRows.ProjectiveLinePrimePair Q := by
  rcases hclass with hbot | ⟨a, b, hab, hspan⟩
  · exact GSTProjectiveLinePrimePair.projectiveLinePrimePair_of_bot Q hbot
  · exact projectiveLinePrimePair_of_span_linear Q a b (hshears a b hab) hspan

end GSTProjectiveLinePrimePairTransport

end -- noncomputable section
