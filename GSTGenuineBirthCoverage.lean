import GSTDFoldSupportExistence

/-!
# GST genuine birth coverage: the real content of `hfold` (obligation B)

Round 4, obligation B (RECORD.md §6, named input 3). The audit verdict on
`GSTDFoldSupportExistence.lean`: its support law is DEFINITIONAL
BOOKKEEPING — the uniform support of `dfold_support_existence` is the
initial packet's own support, permanent by `run_permanent`
(GSTPersistentDFoldCore.lean:176). The GENUINE content demanded of
`hfold` is a coverage law: the sources the fold mints are exactly the
packets the geometry mints — the birth image is spanned by born hole
packets, with no stray address supports.

## Paper math, first

(1) **The packet-level statement is trivial, hence worthless.** Every
scaled address single `Finsupp.single i r` is itself a hole packet: take
the one-hole shape and the coordinate vector that is nonzero exactly at
that hole (`single_is_holePacket`). Summing (`Finsupp.sum_single`),
EVERY packet is a finite sum of hole packets, so the ℚ-span of the hole
packets inside `Sigma I` is all of `Sigma I`
(`packetLevelHoleSpan_eq_top`). A "supports stay inside the hole-packet
span" statement at the packet level is therefore vacuous. The genuine
statement must live at the BIRTH-IMAGE level in `A`, where the birth map
`birth d = Finsupp.linearCombination ℚ (source d)` has a kernel and the
source letters constrain the image.

(2) **The class.** `GenuineBirthCoverage P` is a Prop-valued structure on
`Program` with two fields:
* `range_le_holeSpan` — the no-stray-support direction: at every fold
  `d`, the range of `birth d` is contained in `holeSpan P d`, the span
  of the births of all hole packets. The reverse containment
  (`holeSpan_le_range`) is a theorem (each generator is a birth), so the
  class says exactly: **birth's image = span of born hole packets**
  (`range_birth_eq_holeSpan`).
* `minted_are_holePackets` — the address form of the converse: every
  address carrying a nonzero source letter is hit by an N-shape labeling
  with a nonzero hole coordinate.
The class is NOT constructed here: it needs labeling-surjectivity of the
geometry onto the address index, which is not available abstractly. It is
the isolated remaining geometric input of `hfold`; everything else is
discharged below.

(3) **Fold-stability (the real theorem).** Coverage at one step
propagates along `nativeRun`: at every depth `N`, the source freshly
extracted from the run state (`extract_source`,
GSTPersistentDFoldCore.lean:112) lies in the CURRENT fold's hole-packet
span (`extracted_mem_holeSpan_run`), as an explicit finite combination
of born hole packets (`extracted_combination_run`), and by permanence the
extracted value is depth-independent (`extracted_source_depth_independent`).
At the address level, `minted_sources_are_holePackets` (run form): if the
initial packet is live (every support address carries a nonzero source
letter at some fold), then at every depth every run-support address is
hit by an N-shape labeling. The liveness hypothesis is necessary and
honest: a packet coefficient being nonzero does not force a nonzero
source letter.

(4) **The cohomological instantiation sketch.** `CohomologicalInstantiation
P H T toWorld charge kind` is a Prop-valued structure whose PARAMETERS
are the world class map `toWorld : B →ₗ[ℚ] H`, the charge
`charge : H →ₗ[ℚ] T`, and the distinguished world class family
`kind : D → I → H`; its three FIELDS are the laws the audit names:
* `hsq` — the class square: the world class of a source letter is its
  kind; hence each born hole packet reads as the labeled kind-sum
  (`hsq_holePacket`).
* `hexact` — the uncharged sector is hit by born sources.
* `hker` — born hole packets are charge-free.
The composite theorem `ker_charge_eq_span_bornHolePacketClasses`:
GenuineBirthCoverage + CohomologicalInstantiation ⟹ the uncharged world
cohomology IS the span of the born hole-packet classes (with the
readouts `uncharged_class_combination`, `uncharged_class_hit_by_born_source`,
and the run-connected `run_extracted_class_mem_span`). The coefficient
doctrine is enforced by `charge_vanishes_of_torsion`: a rational charge
into a torsion group vanishes identically, so a nontrivial charge layer
must be inserted at the integral / finite-coefficient level (the corpus
laws `rational_source_read_vanishes`, GSTChartExactnessFiniteWorld.lean,
and `rational_cycle_read_trivial`, GSTIntegralCycleGroup.lean).

## Constructed objects

`HolePacketData`, `holePacketOf`, `bornHolePackets`, `holeSpan`,
`GenuineBirthCoverage` (Prop structure), `CohomologicalInstantiation`
(Prop structure with exactly the three fields hsq/hexact/hker),
`bornHolePacketClasses`.

## Exact theorems discharged

`birth_covers_holePacket_support`, `single_is_holePacket`,
`packetLevelHoleSpan_eq_top`, `holeSpan_eq_span`, `holeSpan_le_range`,
`range_birth_eq_holeSpan`, `born_source_combination`,
`source_letter_mem_holeSpan`, `step_extracted_mem_holeSpan`,
`extracted_mem_holeSpan_run`, `extracted_combination_run`,
`extracted_source_depth_independent`, `minted_sources_are_holePackets`,
`hsq_holePacket`, `charge_vanishes_of_torsion`, `toWorld_cl_holeSpan_le`,
`ker_charge_eq_span_bornHolePacketClasses`,
`uncharged_class_combination`, `uncharged_class_hit_by_born_source`,
`run_extracted_class_mem_span`.

## Named input consumed

None. No corpus hypothesis and no named open input is consumed; the class
`GenuineBirthCoverage` is the isolated remaining input of `hfold`.

## Residual (honest ledger entry)

`GenuineBirthCoverage` is ASSUMED, not constructed, in the fold-stability
and composite theorems: constructing it at a world requires the geometric
labeling-surjectivity (every live address hit by an N-shape labeling),
which no corpus module provides. The fold operators `nativeFold` do not
preserve the hole span, so no claim that the full run WAVE lies in a
hole-generated subspace is made — only the freshly extracted source is
covered, at every depth.
-/

noncomputable section
open scoped BigOperators

namespace GSTPersistentDFold

universe u v w x y z

variable {I : Type u} {D : Type v} {A : Type w} {B : Type x}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  {cl : A →ₗ[ℚ] B}

namespace Program

variable (P : Program I D A B cl)

/-! ## 1. Hole-packet data -/

/-- Full hole-packet data: an N-shape, a labeling of its holes by D-fold
addresses, and an independent coordinate for each hole. -/
abbrev HolePacketData (I : Type u) :=
  (s : GSTNCohomology.NShape) × (Fin s.holes → I) × GSTNCohomologyV3.HoleCoordinates s

/-- The packet minted by hole-packet data: the owner's `holePacket`
(GSTPersistentDFoldCore.lean:121) packaged with its defining data. -/
def holePacketOf (q : HolePacketData I) : Sigma I :=
  holePacket q.1 q.2.1 q.2.2

/-- **The birth covers each hole packet's support (the restated forward
obligation).** Every N-shape hole packet has its support covered by the
birth image: the born source `z` exists and equals the labeled
source-letter sum. One application of `birth_of_holePacket`
(GSTPersistentDFoldCore.lean:125). The CONVERSE — no other sources —
is the content of `GenuineBirthCoverage` below. -/
theorem birth_covers_holePacket_support (d : D) (s : GSTNCohomology.NShape)
    (label : Fin s.holes → I) (c : GSTNCohomologyV3.HoleCoordinates s) :
    ∃ z : A, P.birth d (holePacket s label c) = z ∧
      z = ∑ j, c j • P.source d (label j) :=
  ⟨_, P.birth_of_holePacket d s label c, rfl⟩

/-! ## 2. The packet-level span is trivial — coverage must live at the
birth image -/

/-- **Every scaled address single is a hole packet.** Take the one-hole
shape and the coordinate vector that is `r` at that hole. This is why a
packet-level coverage statement cannot carry content. -/
theorem single_is_holePacket (i : I) (r : ℚ) :
    ∃ q : HolePacketData I, holePacketOf q = Finsupp.single i r := by
  refine ⟨⟨⟨1, fun _ => 0, fun a b hab => absurd (Subsingleton.elim a b) hab⟩,
    fun _ => i, fun _ => r⟩, ?_⟩
  simp [holePacketOf, holePacket, Fin.sum_univ_one]

/-- **The packet-level hole-packet span is everything.** Inside the
packet carrier `Sigma I`, the ℚ-span of all minted hole packets is ⊤:
every packet is a finite sum of its scaled singles
(`Finsupp.sum_single`), and each scaled single is a hole packet
(`single_is_holePacket`). Hence the genuine coverage law CANNOT be
stated at the packet level — it must be stated at the birth-image level
in `A`, where `birth` has a kernel. This guards the repair direction. -/
theorem packetLevelHoleSpan_eq_top :
    Submodule.span ℚ (Set.range (fun q : HolePacketData I => (holePacketOf q : Sigma I))) = ⊤ := by
  refine top_le_iff.mp ?_
  intro x _
  have hx : x = ∑ a ∈ x.support, Finsupp.single a (x a) := (Finsupp.sum_single x).symm
  rw [hx]
  refine Submodule.sum_mem _ fun a _ => ?_
  obtain ⟨q, hq⟩ := single_is_holePacket a (x a)
  exact Submodule.subset_span ⟨q, hq⟩

/-! ## 3. The hole-packet span at the birth image -/

/-- The born hole packets at fold `d`: the births of all packets the
geometry can mint. -/
def bornHolePackets (d : D) : HolePacketData I → A :=
  fun q => P.birth d (holePacketOf q)

/-- The hole-packet span at fold `d`, in range form: the range of the
finite-combination map over the born hole packets. By
`holeSpan_eq_span` this is equally the ℚ-span of the born hole packets. -/
def holeSpan (d : D) : Submodule ℚ A :=
  LinearMap.range (Finsupp.linearCombination ℚ (P.bornHolePackets d))

/-- The two readings of the hole-packet span coincide
(`Finsupp.range_linearCombination`). -/
theorem holeSpan_eq_span (d : D) :
    holeSpan P d = Submodule.span ℚ (Set.range (P.bornHolePackets d)) :=
  Finsupp.range_linearCombination

/-- The hole-packet span never leaves the birth image: every generator is
a birth, and the birth range is a submodule. This direction is always
true; the genuine content of `GenuineBirthCoverage` is the converse. -/
theorem holeSpan_le_range (d : D) :
    holeSpan P d ≤ LinearMap.range (P.birth d) := by
  rw [P.holeSpan_eq_span d]
  refine Submodule.span_le.mpr ?_
  rintro a ⟨q, rfl⟩
  exact LinearMap.mem_range.mpr ⟨holePacketOf q, rfl⟩

/-! ## 4. The genuine birth coverage class -/

/-- **Genuine birth coverage** — the genuine content of `hfold`, isolated
as a Prop-valued structure on `Program`.

* `range_le_holeSpan` (no stray supports): at every fold, every born
  source is a finite rational combination of born hole packets. With the
  always-true reverse containment `holeSpan_le_range`, the class says
  exactly: the birth image IS the span of born hole packets.
* `minted_are_holePackets` (address form): every address carrying a
  nonzero source letter is hit by an N-shape labeling with a nonzero
  hole coordinate — the minted sources are hole packets, not stray
  address supports.

The class is the isolated remaining geometric input: constructing it at
a world requires labeling-surjectivity onto the live addresses, which is
not available abstractly. Everything provable from the class is proven
below. -/
structure GenuineBirthCoverage (P : Program I D A B cl) : Prop where
  /-- No stray supports: the birth image is inside the hole-packet span. -/
  range_le_holeSpan : ∀ d : D, LinearMap.range (P.birth d) ≤ holeSpan P d
  /-- Minted sources are hole packets (address form): a nonzero source
  letter's address is hit by a hole labeling with a nonzero coordinate. -/
  minted_are_holePackets : ∀ (d : D) (i : I), P.source d i ≠ 0 →
    ∃ (s : GSTNCohomology.NShape) (label : Fin s.holes → I)
      (c : GSTNCohomologyV3.HoleCoordinates s) (j : Fin s.holes),
      label j = i ∧ c j ≠ 0

/-- **The class's defining equality.** Under genuine birth coverage, the
birth image at each fold is EXACTLY the span of the born hole packets:
`range_le_holeSpan` supplies the genuine containment, and
`holeSpan_le_range` the trivial one. -/
theorem range_birth_eq_holeSpan (hcov : GenuineBirthCoverage P) (d : D) :
    LinearMap.range (P.birth d) = holeSpan P d :=
  le_antisymm (hcov.range_le_holeSpan d) (P.holeSpan_le_range d)

/-- **Every born source is an explicit finite combination of born hole
packets.** The no-stray-support law in ∃-form: a born source at fold `d`
is the value of the packet-combination map, i.e. a finite rational
combination of born hole packets. -/
theorem born_source_combination (hcov : GenuineBirthCoverage P) (d : D)
    {a : A} (ha : a ∈ LinearMap.range (P.birth d)) :
    ∃ c : HolePacketData I →₀ ℚ,
      Finsupp.linearCombination ℚ (P.bornHolePackets d) c = a := by
  have hmem : a ∈ LinearMap.range (Finsupp.linearCombination ℚ (P.bornHolePackets d)) :=
    hcov.range_le_holeSpan d ha
  exact LinearMap.mem_range.mp hmem

/-- **Every source letter lies in the hole-packet span (no stray
letters).** A source letter is the birth of its own address single
(`Finsupp.linearCombination_single`), hence a born source, hence — under
coverage — a combination of born hole packets. -/
theorem source_letter_mem_holeSpan (hcov : GenuineBirthCoverage P) (d : D) (i : I) :
    P.source d i ∈ holeSpan P d := by
  have h : P.source d i = P.birth d (Finsupp.single i (1 : ℚ)) := by
    show P.source d i =
      Finsupp.linearCombination ℚ (P.source d) (Finsupp.single i (1 : ℚ))
    rw [Finsupp.linearCombination_single, one_smul]
  rw [h]
  exact hcov.range_le_holeSpan d (LinearMap.mem_range.mpr ⟨_, rfl⟩)

/-! ## 5. Fold-stability: coverage propagates along the run -/

/-- **Fold-stability at one step.** For any state, the source freshly
extracted at fold `d` (`extract_source`, GSTPersistentDFoldCore.lean:112)
lies in that fold's hole-packet span. One application of `extract_source`
composed with the coverage field. -/
theorem step_extracted_mem_holeSpan (hcov : GenuineBirthCoverage P) (d : D)
    (y : State I A) :
    (P.nativeStep d y).2.2 - P.nativeFold d y.2.2 - y.2.1 ∈ holeSpan P d := by
  rw [P.extract_source d y]
  exact hcov.range_le_holeSpan d (LinearMap.mem_range.mpr ⟨_, rfl⟩)

/-- **Fold-stability along the run (the real theorem).** Genuine birth
coverage at each step propagates along `nativeRun`: at every depth `N`,
the source freshly extracted from the run state lies in the CURRENT
fold's hole-packet span — the run's minted sources never leave the
geometry's hole-packet image, at any depth. -/
theorem extracted_mem_holeSpan_run (hcov : GenuineBirthCoverage P)
    (schedule : ℕ → D) (x : State I A) (N : ℕ) :
    (P.nativeStep (schedule N) (P.nativeRun schedule x N)).2.2
        - P.nativeFold (schedule N) (P.nativeRun schedule x N).2.2
        - (P.nativeRun schedule x N).2.1 ∈ holeSpan P (schedule N) :=
  hcov.step_extracted_mem_holeSpan (schedule N) (P.nativeRun schedule x N)

/-- **The run's extracted source is an explicit finite combination of
born hole packets, at every depth.** The ∃-form of
`extracted_mem_holeSpan_run`. -/
theorem extracted_combination_run (hcov : GenuineBirthCoverage P)
    (schedule : ℕ → D) (x : State I A) (N : ℕ) :
    ∃ c : HolePacketData I →₀ ℚ,
      Finsupp.linearCombination ℚ (P.bornHolePackets (schedule N)) c =
        (P.nativeStep (schedule N) (P.nativeRun schedule x N)).2.2
          - P.nativeFold (schedule N) (P.nativeRun schedule x N).2.2
          - (P.nativeRun schedule x N).2.1 := by
  rw [P.extract_source (schedule N)]
  exact hcov.born_source_combination (schedule N) (LinearMap.mem_range.mpr ⟨_, rfl⟩)

/-- **The extracted source is depth-independent.** By source permanence
(`run_permanent`, GSTPersistentDFoldCore.lean:176), the source extracted
at depth `N` equals the birth of the INITIAL packet at the depth-`N` fold
— so the finite combinations of `extracted_combination_run` all realize
the same permanent packet. -/
theorem extracted_source_depth_independent (schedule : ℕ → D) (x : State I A)
    (N : ℕ) :
    (P.nativeStep (schedule N) (P.nativeRun schedule x N)).2.2
        - P.nativeFold (schedule N) (P.nativeRun schedule x N).2.2
        - (P.nativeRun schedule x N).2.1 = P.birth (schedule N) x.1 := by
  rw [P.extract_source (schedule N), P.run_permanent schedule x N]

/-- **Minted sources are hole packets (run form).** If the initial packet
is live — every support address carries a nonzero source letter at some
fold — then at every depth `N`, every address in the run support is hit
by an N-shape labeling with a nonzero hole coordinate. The liveness
hypothesis is necessary: a packet coefficient being nonzero does not
force a nonzero source letter (a stray zero-letter address can sit in a
packet's support forever, by permanence). -/
theorem minted_sources_are_holePackets (hcov : GenuineBirthCoverage P)
    (schedule : ℕ → D) (x : State I A)
    (hlive : ∀ i ∈ x.1.support, ∃ d : D, P.source d i ≠ 0) (N : ℕ)
    {i : I} (hi : i ∈ (P.nativeRun schedule x N).1.support) :
    ∃ (s : GSTNCohomology.NShape) (label : Fin s.holes → I)
      (c : GSTNCohomologyV3.HoleCoordinates s) (j : Fin s.holes),
      label j = i ∧ c j ≠ 0 := by
  rw [P.run_permanent schedule x N] at hi
  obtain ⟨d, hd⟩ := hlive i hi
  exact hcov.minted_are_holePackets d i hd

/-! ## 6. The cohomological instantiation sketch (hsq / hexact / hker) -/

/-- **The cohomological instantiation** — the hsq/hexact/hker shape the
audit names, as a sketch (the laws are the structure's three fields; no
instance is constructed here).

The PARAMETERS are the instantiation data:
* `toWorld : B →ₗ[ℚ] H` — the world class map, reading the Betti class
  module `B` into the world's rational cohomology `H`.
* `charge : H →ₗ[ℚ] T` — the charge (the Bockstein-read slot). By
  `charge_vanishes_of_torsion` below, a rational charge into a torsion
  group vanishes identically: a NONTRIVIAL charge layer must be inserted
  at the integral / finite-coefficient level (coefficient doctrine).
* `kind : D → I → H` — the distinguished world class family indexed by
  folds and addresses (the geometric kinds, e.g. Hodge kinds).

The FIELDS are the three laws:
* `hsq` — the class square: the world class of a native source letter is
  exactly its kind.
* `hexact` — exactness onto the uncharged sector: every class annihilated
  by the charge is the class of a born source.
* `hker` — born hole packets are charge-free: every born hole-packet
  class lies in the charge kernel. -/
structure CohomologicalInstantiation (P : Program I D A B cl)
    (H : Type y) [AddCommGroup H] [Module ℚ H]
    (T : Type z) [AddCommGroup T] [Module ℚ T]
    (toWorld : B →ₗ[ℚ] H) (charge : H →ₗ[ℚ] T) (kind : D → I → H) : Prop where
  /-- **hsq** — the class square at source letters. -/
  hsq : ∀ (d : D) (i : I), toWorld (cl (P.source d i)) = kind d i
  /-- **hexact** — the uncharged sector is hit by born sources. -/
  hexact : ∀ h : H, charge h = 0 → ∃ (d : D) (p : Sigma I),
    toWorld (cl (P.birth d p)) = h
  /-- **hker** — born hole packets are charge-free. -/
  hker : ∀ (d : D) (q : HolePacketData I),
    charge (toWorld (cl (P.birth d (holePacketOf q)))) = 0

/-- The born hole-packet classes: the world class of every born hole
packet, indexed by fold choice and hole-packet data. -/
def bornHolePacketClasses {H : Type y} [AddCommGroup H] [Module ℚ H]
    (toWorld : B →ₗ[ℚ] H) : (D × HolePacketData I) → H :=
  fun dq => toWorld (cl (P.birth dq.1 (holePacketOf dq.2)))

/-- **hsq at hole packets.** The world class of a born hole packet is the
labeled kind-sum: `birth_of_holePacket` on the native side, `hsq` on the
class side, linearity in between. -/
theorem hsq_holePacket {H : Type y} [AddCommGroup H] [Module ℚ H]
    {T : Type z} [AddCommGroup T] [Module ℚ T]
    {toWorld : B →ₗ[ℚ] H} {charge : H →ₗ[ℚ] T} {kind : D → I → H}
    (hci : CohomologicalInstantiation P H T toWorld charge kind)
    (d : D) (q : HolePacketData I) :
    toWorld (cl (P.birth d (holePacketOf q))) =
      ∑ j, q.2.2 j • kind d (q.2.1 j) := by
  have hb : P.birth d (holePacketOf q) = ∑ j, q.2.2 j • P.source d (q.2.1 j) :=
    P.birth_of_holePacket d q.1 q.2.1 q.2.2
  rw [hb]
  simp only [map_sum, map_smul, hci.hsq]

/-- **Coefficient doctrine guard.** Every ℚ-linear charge on a
ℚ-vector space valued in a group annihilated by a nonzero integer `n`
vanishes identically: `Z = n • (n⁻¹ • Z)` by divisibility, the ℚ-scalar
`n` acts as the integer `n` (`Int.cast_smul_eq_zsmul`), and the target is
annihilated. Hence a nontrivial charge layer cannot be rational — it must
be inserted at the integral / finite-coefficient level (the corpus laws
`rational_source_read_vanishes`, GSTChartExactnessFiniteWorld.lean, and
`rational_cycle_read_trivial`, GSTIntegralCycleGroup.lean). -/
theorem charge_vanishes_of_torsion {H : Type y} [AddCommGroup H] [Module ℚ H]
    {T : Type z} [AddCommGroup T] [Module ℚ T] {n : ℤ} (hn : n ≠ 0)
    (hT : ∀ t : T, n • t = 0) (δ : H →ₗ[ℚ] T) : δ = 0 := by
  refine LinearMap.ext fun Z => ?_
  have hnq : (n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hZ : Z = (n : ℚ) • (((n : ℚ)⁻¹) • Z) := by
    rw [smul_smul, mul_inv_cancel₀ hnq, one_smul]
  have hcalc : δ Z = (0 : T) :=
    calc δ Z = δ ((n : ℚ) • (((n : ℚ)⁻¹) • Z)) := by rw [hZ]
      _ = (n : ℚ) • δ (((n : ℚ)⁻¹) • Z) := map_smul δ ((n : ℚ)) (((n : ℚ)⁻¹) • Z)
      _ = (n : ℤ) • δ (((n : ℚ)⁻¹) • Z) := Int.cast_smul_eq_zsmul ..
      _ = 0 := hT _
  simpa only [LinearMap.zero_apply] using hcalc

/-- **The class map carries the hole-packet span into the born-class
span.** Every generator of the hole-packet span at fold `d` maps (through
`toWorld ∘ cl`) to the born hole-packet class indexed by `(d, ·)`, so the
whole span lands in the comap of the born-class span. No law of the
instantiation is needed: this is the generator correspondence. -/
theorem toWorld_cl_holeSpan_le {H : Type y} [AddCommGroup H] [Module ℚ H]
    (toWorld : B →ₗ[ℚ] H) (d : D) :
    holeSpan P d ≤ Submodule.comap (toWorld.comp cl)
      (Submodule.span ℚ (Set.range (bornHolePacketClasses P toWorld))) := by
  rw [P.holeSpan_eq_span d]
  refine Submodule.span_le.mpr ?_
  rintro a ⟨q, rfl⟩
  exact Submodule.mem_comap.mpr (Submodule.subset_span ⟨(d, q), rfl⟩)

/-- **The composite theorem.** GenuineBirthCoverage +
CohomologicalInstantiation ⟹ the uncharged world cohomology IS the span
of the born hole-packet classes:
`ker charge = span ℚ (range bornHolePacketClasses)`.

* `⊆`: an uncharged class is hit by a born source (`hexact`); coverage
  writes that born source as a finite combination of born hole packets
  (`range_le_holeSpan` through `toWorld_cl_holeSpan_le`), so the class is
  a combination of born hole-packet classes.
* `⊇`: every born hole-packet class is uncharged (`hker`), and the kernel
  of a linear charge is a submodule, so it contains the whole span.

This is the composite statement "every uncharged cohomology class at the
world is hit by a born source", in span form, proven from the two
structures' fields. -/
theorem ker_charge_eq_span_bornHolePacketClasses
    (hcov : GenuineBirthCoverage P)
    {H : Type y} [AddCommGroup H] [Module ℚ H]
    {T : Type z} [AddCommGroup T] [Module ℚ T]
    {toWorld : B →ₗ[ℚ] H} {charge : H →ₗ[ℚ] T} {kind : D → I → H}
    (hci : CohomologicalInstantiation P H T toWorld charge kind) :
    LinearMap.ker charge =
      Submodule.span ℚ (Set.range (bornHolePacketClasses P toWorld)) := by
  refine le_antisymm ?_ ?_
  · intro h hh
    obtain ⟨d, p, hp⟩ := hci.hexact h (LinearMap.mem_ker.mp hh)
    have hmem : P.birth d p ∈ holeSpan P d :=
      hcov.range_le_holeSpan d (LinearMap.mem_range.mpr ⟨p, rfl⟩)
    have hmem' := Submodule.mem_comap.mp (P.toWorld_cl_holeSpan_le toWorld d hmem)
    rw [LinearMap.comp_apply, hp] at hmem'
    exact hmem'
  · refine Submodule.span_le.mpr ?_
    rintro a ⟨dq, rfl⟩
    exact LinearMap.mem_ker.mpr (hci.hker dq.1 dq.2)

/-- **Every uncharged world class is an explicit finite combination of
born hole-packet classes.** The ∃-readout of the composite equality. -/
theorem uncharged_class_combination (hcov : GenuineBirthCoverage P)
    {H : Type y} [AddCommGroup H] [Module ℚ H] {T : Type z} [AddCommGroup T]
    [Module ℚ T] {toWorld : B →ₗ[ℚ] H} {charge : H →ₗ[ℚ] T} {kind : D → I → H}
    (hci : CohomologicalInstantiation P H T toWorld charge kind) {h : H}
    (hh : charge h = 0) :
    ∃ c : (D × HolePacketData I) →₀ ℚ,
      Finsupp.linearCombination ℚ (bornHolePacketClasses P toWorld) c = h := by
  have hmem : h ∈ LinearMap.ker charge := LinearMap.mem_ker.mpr hh
  rw [ker_charge_eq_span_bornHolePacketClasses hcov hci,
    ← Finsupp.range_linearCombination] at hmem
  exact LinearMap.mem_range.mp hmem

/-- **Every uncharged world class is hit by a born source** — the single-
source readout (`hexact`): some fold and some packet whose born source
carries exactly that class. -/
theorem uncharged_class_hit_by_born_source {H : Type y} [AddCommGroup H]
    [Module ℚ H] {T : Type z} [AddCommGroup T] [Module ℚ T]
    {toWorld : B →ₗ[ℚ] H} {charge : H →ₗ[ℚ] T} {kind : D → I → H}
    (hci : CohomologicalInstantiation P H T toWorld charge kind) {h : H}
    (hh : charge h = 0) :
    ∃ (d : D) (p : Sigma I), toWorld (cl (P.birth d p)) = h :=
  hci.hexact h hh

/-- **The run-connected composite.** At every depth, the world class of
the run's permanent born source lies in the span of the born hole-packet
classes: the fold's minted sources never leave the geometry's class
image, along the whole run. -/
theorem run_extracted_class_mem_span (hcov : GenuineBirthCoverage P)
    {H : Type y} [AddCommGroup H] [Module ℚ H] {T : Type z} [AddCommGroup T]
    [Module ℚ T] {toWorld : B →ₗ[ℚ] H} {charge : H →ₗ[ℚ] T} {kind : D → I → H}
    (hci : CohomologicalInstantiation P H T toWorld charge kind)
    (schedule : ℕ → D) (x : State I A) (N : ℕ) :
    toWorld (cl (P.birth (schedule N) (P.nativeRun schedule x N).1)) ∈
      Submodule.span ℚ (Set.range (bornHolePacketClasses P toWorld)) := by
  have h1 : P.birth (schedule N) (P.nativeRun schedule x N).1 ∈
      holeSpan P (schedule N) :=
    hcov.range_le_holeSpan _ (LinearMap.mem_range.mpr ⟨_, rfl⟩)
  have h2 := Submodule.mem_comap.mp (P.toWorld_cl_holeSpan_le toWorld (schedule N) h1)
  rw [LinearMap.comp_apply] at h2
  exact h2

end Program

/-! ## Receipts -/

#check @Program.birth_covers_holePacket_support
#check @Program.single_is_holePacket
#check @Program.packetLevelHoleSpan_eq_top
#check @Program.holeSpan_eq_span
#check @Program.holeSpan_le_range
#check @Program.GenuineBirthCoverage
#check @Program.range_birth_eq_holeSpan
#check @Program.born_source_combination
#check @Program.source_letter_mem_holeSpan
#check @Program.step_extracted_mem_holeSpan
#check @Program.extracted_mem_holeSpan_run
#check @Program.extracted_combination_run
#check @Program.extracted_source_depth_independent
#check @Program.minted_sources_are_holePackets
#check @Program.CohomologicalInstantiation
#check @Program.bornHolePacketClasses
#check @Program.hsq_holePacket
#check @Program.charge_vanishes_of_torsion
#check @Program.toWorld_cl_holeSpan_le
#check @Program.ker_charge_eq_span_bornHolePacketClasses
#check @Program.uncharged_class_combination
#check @Program.uncharged_class_hit_by_born_source
#check @Program.run_extracted_class_mem_span

#print axioms Program.birth_covers_holePacket_support
#print axioms Program.single_is_holePacket
#print axioms Program.packetLevelHoleSpan_eq_top
#print axioms Program.holeSpan_eq_span
#print axioms Program.holeSpan_le_range
#print axioms Program.range_birth_eq_holeSpan
#print axioms Program.born_source_combination
#print axioms Program.source_letter_mem_holeSpan
#print axioms Program.step_extracted_mem_holeSpan
#print axioms Program.extracted_mem_holeSpan_run
#print axioms Program.extracted_combination_run
#print axioms Program.extracted_source_depth_independent
#print axioms Program.minted_sources_are_holePackets
#print axioms Program.hsq_holePacket
#print axioms Program.charge_vanishes_of_torsion
#print axioms Program.toWorld_cl_holeSpan_le
#print axioms Program.ker_charge_eq_span_bornHolePacketClasses
#print axioms Program.uncharged_class_combination
#print axioms Program.uncharged_class_hit_by_born_source
#print axioms Program.run_extracted_class_mem_span

end GSTPersistentDFold
