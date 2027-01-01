/-
GLMPairE.lean — GLM-PROPOSED, UNCHECKED (worker Wave 2, pair E).

Typed against the repository's own definitions at d3b23085 (branch
glm53/universal-gst-word; pinned Mathlib 4.33.0-rc2).  NOT elaborated: this worker was not
permitted to run lake/lean.  EVERY declaration below is GLM-PROPOSED: none is a statement of
the owner.  The file contains no proof placeholder, no kernel-bridging tactic, no native
decision procedure, no new postulate, no changed target, no image-defined target and no
renamed completeness premise.  The target
`GSTHodgeProofSpine.GSTHypothesis (GSTCanonicalGenuineFamily.canonicalGenuineFamilyOf inp)`
is not redefined, restated or replaced; §3 proves equivalences ABOUT it.

Question answered (W2-E-native-source.md): does `GSTOwnerNativeSourceConstruction` produce a
native seed cycle at an arbitrary (V, p) — a `Z : codimensionCycles V.X p` whose canonical
cycle class is a nonzero Hodge class — from free data, or is `hZ` a supplied premise?

The Lean-exact facts behind that answer:

* §1 `NativeSeedAt` is the native-seed statement at one (V, p).  Its `∈ U` conjunct is free
  (`canonical_algebraic_is_hodge`, the spine field G0-D); `nativeSeedAt_of_nonzero_class`
  says the whole content is the NONVANISHING of the class.
* §1 `native_seed_of_factored_read` is the smallest lemma that turns the owner's construction
  into a native seed at (V, p): the owner's datum with its abstract source module `A`
  instantiated by `codimensionCycles V.X p`.  It needs two hypotheses and BOTH are absent
  from `OwnerSourceDatum`, from `hZ` and from `GSTNativeColumnConstruction.NativeColumnTransport`:
  the finite read `cl` must factor through the GENUINE cycle-class map, and one receipt of
  the landed support must be a nonzero integer.
* §2 `fiber_nontrivial_of_nativeSeedAt`: the requested quantifier structure
  `∀ V p, ∃ Z : codimensionCycles V.X p, class ∈ U ∧ class ≠ 0` forces every Hodge fibre of
  the canonical family to be nontrivial.  The structure is therefore stated (`NativeSeedLaw`)
  guarded by `Nontrivial (ClassicalHodgeFiber …)`, which is the smallest form that can hold.
* §3 `GSTHypothesis_unfold`, `orbit_law_at_weight_iff_certificate_at_some_seed`: the target
  at (V, p) is "one native seed + one realized word + a cyclic Hodge orbit"; its seed
  carries NO nonvanishing condition.  `seed_class_ne_zero_of_cyclic` shows the target's seed
  is nonzero exactly when the fibre is nontrivial, and `nativeSeedAt_of_orbit_law` that the
  target gives the native seed.  The converse is open: a seed gives neither the word nor
  the spanning (`CertificateAtSomeSeed` names exactly what is missing).
-/
import GSTOwnerNativeSourceConstruction
import GSTCanonicalGenuineFamily

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTGeometricRealizationStage2F
open GSTGeometricRealizationStage2G
open GSTClassicalHodgeFiberedCosmology
open GSTClassicalHodgeRealizedCorrespondenceKrylovFinale
open GSTHodgeSingleHypothesisConditional
open GSTCanonicalGenuineFamily

namespace GLMPairE

/-! ## §1 The native seed at one (V, p) and the smallest lemma -/

/-- GLM-PROPOSED.  The native-seed statement at one (V, p): a genuine codimension-p cycle
of `V.X` whose canonical cycle class is a rational (p,p) Hodge class (`U` is
`rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p)`) and is
nonzero.  This is NOT a field of the target's certificate; the target's `seed_hodge` field
carries only the membership conjunct. -/
def NativeSeedAt (inp : ClassicalG0Inputs) (V : SmoothProjectiveComplexScheme) (p : Nat) :
    Prop :=
  ∃ Z : codimensionCycles V.X p,
    (canonicalGenuineFamilyOf inp V).cycleClass p Z ∈
      rationalHodgeSubspace ((canonicalGenuineFamilyOf inp V).hodgeBigrading p) ∧
    (canonicalGenuineFamilyOf inp V).cycleClass p Z ≠ 0

/-- GLM-PROPOSED.  The membership conjunct of `NativeSeedAt` is free for every genuine
cycle (spine field G0-D through `canonical_algebraic_is_hodge`); the whole content of the
native-seed statement is the nonvanishing of the class. -/
theorem nativeSeedAt_of_nonzero_class (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) (Z : codimensionCycles V.X p)
    (hZ : (canonicalGenuineFamilyOf inp V).cycleClass p Z ≠ 0) :
    NativeSeedAt inp V p := by
  refine ⟨Z, ?_, hZ⟩
  exact canonical_algebraic_is_hodge inp V p Z

/-- GLM-PROPOSED.  THE SMALLEST LEMMA turning the native source construction into a native
seed at (V, p).  `D` is the owner's datum (`GSTOwnerNativeSource.OwnerSourceDatum`) with its
abstract source module `A` instantiated by the native cycle module `codimensionCycles V.X p`
(a `Submodule ℚ (AlgebraicCycle V.X ℚ)`), and `hZ` is the owner's matching law
(GSTOwnerNativeSourceConstruction.lean:95) at that instantiation.  Two hypotheses are
needed; neither occurs in the datum, in `hZ`, or in `NativeColumnTransport`:

  `hfac` — the datum's finite read `cl` is one family of linear reads of the GENUINE
          cycle-class map (`D.cl = ev ∘ cycleClass`);
  `hne`  — one receipt of the landed support `b j` is a nonzero integer.

Under them the owner's own column `D.Z j` is a native seed: `∈ U` is the spine field and
`≠ 0` follows from the matching law.  No budget, unit, diagonal, triangularity, carry or
projection hypothesis and no primality are used. -/
theorem native_seed_of_factored_read (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    {Hs : Type} [AddCommGroup Hs] {c : ℕ}
    (D : GSTOwnerNativeSource.OwnerSourceDatum (codimensionCycles V.X p) Hs c)
    (hfac : ∃ ev : RationalSingularCohomology (inp.analytification V) (2 * p) →ₗ[ℚ]
        (Fin c → ℚ),
        D.cl = ev.comp ((canonicalGenuineFamilyOf inp V).cycleClass p))
    (j i : Fin c) (hne : D.P (D.b j) i ≠ 0)
    (hZ : ∀ i j, D.cl (D.Z j) i = (D.P (D.b j) i : ℚ)) :
    NativeSeedAt inp V p := by
  obtain ⟨ev, hev⟩ := hfac
  have hcl : D.cl (D.Z j) i ≠ 0 := by
    rw [hZ i j]
    exact Int.cast_ne_zero.mpr hne
  have hclass : (canonicalGenuineFamilyOf inp V).cycleClass p (D.Z j) ≠ 0 := by
    intro h0
    have hi : D.cl (D.Z j) i =
        ev ((canonicalGenuineFamilyOf inp V).cycleClass p (D.Z j)) i := by
      rw [hev]
      rfl
    have hzero : ev ((canonicalGenuineFamilyOf inp V).cycleClass p (D.Z j)) i =
        (0 : Fin c → ℚ) i := by
      have e : (canonicalGenuineFamilyOf inp V).cycleClass p (D.Z j) =
          (0 : RationalSingularCohomology (inp.analytification V) (2 * p)) := h0
      rw [e, map_zero]
    exact hcl (hi.trans hzero)
  refine ⟨D.Z j, ?_, hclass⟩
  exact canonical_algebraic_is_hodge inp V p (D.Z j)

/-! ## §2 The every-weight quantifier structure -/

/-- GLM-PROPOSED.  The requested quantifier structure, unguarded:
`∀ V p, ∃ Z : codimensionCycles V.X p, class ∈ U ∧ class ≠ 0`. -/
def NativeSeedEveryWeight (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat), NativeSeedAt inp V p

/-- GLM-PROPOSED.  The native-seed statement at (V, p) forces the rational (p,p) Hodge
fibre at (V, p) to be nontrivial.  Consequently `NativeSeedEveryWeight` fails at every
(V, p) whose Hodge fibre is trivial, whereas the target's per-weight statement is a
statement about the orbit of a seed and carries no nonvanishing condition at all. -/
theorem fiber_nontrivial_of_nativeSeedAt (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat) (h : NativeSeedAt inp V p) :
    Nontrivial (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) := by
  obtain ⟨Z, hU, hne⟩ := h
  refine ⟨⟨(canonicalGenuineFamilyOf inp V).cycleClass p Z, hU⟩, 0, ?_⟩
  intro heq
  have h0 : (canonicalGenuineFamilyOf inp V).cycleClass p Z = 0 := congrArg Subtype.val heq
  exact hne h0

/-- GLM-PROPOSED.  The smallest every-weight lemma that can hold: the requested quantifier
structure guarded at the weights whose Hodge fibre is trivial (where `NativeSeedAt` is
impossible by `fiber_nontrivial_of_nativeSeedAt`).  Its hypotheses are the per-weight
instances of `native_seed_of_factored_read`: at every (V, p) a datum on the native cycle
module whose read factors through the genuine cycle class and which has a nonzero receipt. -/
def NativeSeedLaw (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    Nontrivial (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) →
      NativeSeedAt inp V p

/-- GLM-PROPOSED.  The hypotheses `NativeSeedLaw` would need, stated as a proposition: at
every (V, p) with nontrivial Hodge fibre there is an owner datum on the native cycle
module, a factorization of its read through the genuine cycle class, and a nonzero receipt
of a landed support column.  Nothing in `GSTOwnerNativeSourceConstruction.lean` or
`GSTNativeColumnConstruction.lean` produces any of the three at an arbitrary (V, p). -/
def NativeSeedLawInputs (inp : ClassicalG0Inputs) : Prop :=
  ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
    Nontrivial (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p) →
      ∃ (Hs : Type) (_ : AddCommGroup Hs) (c : ℕ),
        ∃ D : GSTOwnerNativeSource.OwnerSourceDatum (codimensionCycles V.X p) Hs c,
          (∃ ev : RationalSingularCohomology (inp.analytification V) (2 * p) →ₗ[ℚ]
              (Fin c → ℚ),
            D.cl = ev.comp ((canonicalGenuineFamilyOf inp V).cycleClass p)) ∧
          (∃ j i : Fin c, D.P (D.b j) i ≠ 0) ∧
          (∀ i j, D.cl (D.Z j) i = (D.P (D.b j) i : ℚ))

/-- GLM-PROPOSED.  The inputs deliver the law: one application of
`native_seed_of_factored_read` per weight. -/
theorem nativeSeedLaw_of_inputs (inp : ClassicalG0Inputs) (h : NativeSeedLawInputs inp) :
    NativeSeedLaw inp := by
  intro V p htriv
  obtain ⟨Hs, inst, c, D, ⟨ev, hev⟩, ⟨j, i, hne⟩, hZ⟩ := h V p htriv
  haveI := inst
  exact @native_seed_of_factored_read inp V p Hs inst c D ⟨ev, hev⟩ j i hne hZ

/-! ## §3 What the target asks at (V, p), and what a seed does not give -/

/-- GLM-PROPOSED.  The target for the canonical family, unfolded at every (V, p): one
certificate (word, word_hodge, seedCycle, seed_hodge) whose Hodge orbit spans the fibre.
Definitional; the target is not changed. -/
theorem GSTHypothesis_unfold (inp : ClassicalG0Inputs) :
    GSTHodgeProofSpine.GSTHypothesis (canonicalGenuineFamilyOf inp) ↔
      ∀ (V : SmoothProjectiveComplexScheme) (p : Nat),
        ∃ C : RealizedCorrespondenceKrylovCertificate V (canonicalGenuineFamilyOf inp V) p,
          C.IsKrylovCyclic :=
  Iff.rfl

/-- GLM-PROPOSED.  The target's per-weight content with the native seed named: one genuine
cycle, one realized word, and a cyclic Hodge orbit starting from that cycle. -/
def CertificateAtSomeSeed (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V)
    (p : Nat) : Prop :=
  ∃ Z : codimensionCycles V.X p,
    ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
      C.seedCycle = Z ∧ C.IsKrylovCyclic

/-- GLM-PROPOSED.  At one weight the target is exactly "a certificate at some native
seed".  The seed's only constraint is `seed_hodge` (membership in U); no nonzero-class
condition is imposed on it by the target. -/
theorem orbit_law_at_weight_iff_certificate_at_some_seed
    (V : SmoothProjectiveComplexScheme) (H : HodgeBigradedBettiData V) (p : Nat) :
    (∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic) ↔
      CertificateAtSomeSeed V H p := by
  constructor
  · intro h
    obtain ⟨C, hcyc⟩ := h
    exact (⟨C.seedCycle, C, rfl, hcyc⟩ :
      ∃ Z : codimensionCycles V.X p,
        ∃ C : RealizedCorrespondenceKrylovCertificate V H p,
          C.seedCycle = Z ∧ C.IsKrylovCyclic)
  · intro h
    obtain ⟨Z, C, hZ, hcyc⟩ := h
    exact (⟨C, hcyc⟩ : ∃ C : RealizedCorrespondenceKrylovCertificate V H p, C.IsKrylovCyclic)

/-- GLM-PROPOSED.  The target's seed has nonzero class exactly when the Hodge fibre is
nontrivial: a cyclic orbit cannot start at zero, because the orbit of zero is zero and the
span of zero is the bottom submodule. -/
theorem seed_class_ne_zero_of_cyclic {V : SmoothProjectiveComplexScheme}
    {H : HodgeBigradedBettiData V} {p : Nat}
    (C : RealizedCorrespondenceKrylovCertificate V H p) (hcyc : C.IsKrylovCyclic)
    (htriv : Nontrivial (ClassicalHodgeFiber V H p)) :
    H.cycleClass p C.seedCycle ≠ 0 := by
  intro h0
  have hseed : C.seed = 0 := Subtype.ext h0
  have horbit : ∀ n : Nat, C.hodgeOrbit n = 0 := by
    intro n
    induction n with
    | zero => exact hseed
    | succ n ih =>
        have h1 : C.hodgeOrbit (n + 1) = C.hodgeOperator (C.hodgeOrbit n) := rfl
        rw [h1, ih, map_zero]
  have hspan : (Submodule.span ℚ (Set.range C.hodgeOrbit) :
      Submodule ℚ (ClassicalHodgeFiber V H p)) = ⊥ :=
    le_antisymm
      (Submodule.span_le.2
        (by rintro x ⟨n, rfl⟩; exact (Submodule.mem_bot ℚ).mp (horbit n)))
      bot_le
  have hcyc' : (Submodule.span ℚ (Set.range C.hodgeOrbit) :
      Submodule ℚ (ClassicalHodgeFiber V H p)) = ⊤ := hcyc
  have htop : (⊤ : Submodule ℚ (ClassicalHodgeFiber V H p)) = ⊥ := hcyc'.symm.trans hspan
  have hx : ∀ x ∈ (⊤ : Submodule ℚ (ClassicalHodgeFiber V H p)), x = 0 := by
    intro x hxmem
    rw [← htop] at hxmem
    exact (Submodule.mem_bot ℚ).mp hxmem
  obtain ⟨x, y, hxy⟩ := htriv.exists_pair_ne
  exact hxy ((hx x Submodule.mem_top).trans (hx y Submodule.mem_top).symm)

/-- GLM-PROPOSED.  At a weight with nontrivial Hodge fibre the target yields the native
seed: the certificate's `seedCycle`.  The seed statement discards `word`, `word_hodge` and
`IsKrylovCyclic`; nothing here recovers them. -/
theorem nativeSeedAt_of_orbit_law (inp : ClassicalG0Inputs)
    (V : SmoothProjectiveComplexScheme) (p : Nat)
    (h : NativeGSTSingleFoldOrbitLaw V (canonicalGenuineFamilyOf inp V))
    (htriv : Nontrivial (ClassicalHodgeFiber V (canonicalGenuineFamilyOf inp V) p)) :
    NativeSeedAt inp V p := by
  obtain ⟨C, hcyc⟩ := h p
  refine ⟨C.seedCycle, ?_, seed_class_ne_zero_of_cyclic C hcyc htriv⟩
  exact C.seed_hodge

end GLMPairE

end -- noncomputable section
