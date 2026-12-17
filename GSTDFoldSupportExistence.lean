import GSTPersistentDFoldCore

/-!
# GST D-fold support existence: finite packets, N-cohomology bridge,
fold stability

Round 3, obligation B: the support-existence laws extracted from the
owner's D-fold source machinery in `GSTPersistentDFoldCore.lean`.

## Consumed corpus theorems (GSTPersistentDFoldCore.lean line numbers)

* `Program.birth` (:61): the Betti birth of a packet is the actual
  `Finsupp.linearCombination` of the native source letters.
* `Program.State` (:68) and `Program.nativeStep` (:70): the two-state
  curvature memory carrying a persistent source packet.
* `Program.bettiStep` (:73) and `Program.classState` (:76).
* `Program.step_square` (:79): the recursion square between the
  native fold step and the Betti fold step.
* `Program.source_permanent` (:83): one fold step preserves the
  source sector definitionally.
* `Program.extract_source` (:112): the source letter is recovered
  exactly from the new wave and the two old states.
* `Program.holePacket` (:121) and `Program.birth_of_holePacket`
  (:125): an N-shape's independent hole coordinates become a finite
  packet whose birth is the labeled source-letter sum.
* `Program.nativeRun` (:160) and `Program.run_permanent` (:176):
  scheduled iteration and packet permanence along the whole run.
* The carrier doctrine `Sigma I = I →₀ ℚ` (:31, with the header law
  "each actual cycle computation uses finite support", :29-31):
  every packet is finite-support by construction, not by an extra
  axiom.

## What is proven here

1. Finite-packet source existence (`birth_covers_packet`,
   `birth_covers_finset`, `birth_covers_packet_finset`): every finite
   packet of addresses is realized by its birth as an explicit finite
   sum of native source letters over a finite address set; the fold's
   extracted source is exactly that born packet
   (`extract_source_covers_packet`, one application of :112).
2. Support existence (`dfold_state_decomposition`,
   `dfold_support_existence`): the state's image through the fold
   decomposes through a finitely-supported packet, and for every
   state x, every schedule, every depth N and every fold choice d
   there is a finite address set S (a `Finset I`) supporting the
   run's source packet, over which the birth realizes the packet.
   The witness is the initial packet's own finite support; permanence
   (:83, :176) makes it independent of N. No State-construction lemma
   is needed: the carrier `Sigma I` (:31) is finite-support by
   construction.
3. N-cohomology bridge (`dfold_holePacket_support_existence`,
   `dfold_nshape_source_exists`): every N-shape's hole packet has a
   D-fold-born source, computed as the labeled source-letter sum
   (one application of :125).
4. Fold stability (`dfold_support_permanence`,
   `dfold_support_permanence_run`, `dfold_support_stability`,
   `dfold_betti_source_permanence`): the support-existence law is
   stable under the fold iteration — the support sector is permanent
   under one step (one application of :83), along the whole run
   (:176), uniformly in depth and fold choice, and the recursion
   square (:79) carries the same permanent packet to the Betti face.

## Residual (honest ledger entry)

The support GRADE on arbitrary varieties is NOT proven here and is
not provable from the corpus: no grade API (no support-size bound by
a geometric invariant of a projective variety) exists anywhere in the
repository, and the campaign audit flagged the earlier point-pair
support counts (GSTCampaignSupportLaws.lean) as defective. The
index I is an arbitrary cardinal carrier; finite-support existence
is the strongest true support law the D-fold machinery provides.
-/

noncomputable section
open scoped BigOperators

namespace GSTPersistentDFold

universe u v w x

variable {I : Type u} {D : Type v} {A : Type w} {B : Type x}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  {cl : A →ₗ[ℚ] B}

namespace Program

variable (P : Program I D A B cl)

/-! ## 1. The finite-support source theorem -/

/-- **Finite-support source theorem (packet form).** Every finite
packet of addresses has its source realized: the birth (:61) of any
packet `p` is exactly the finite sum of the native source letters
over the packet's own finite address support. This is the header law
"each actual cycle computation uses finite support"
(GSTPersistentDFoldCore.lean:29-31) made explicit for the fold's
source machinery. -/
theorem birth_covers_packet (d : D) (p : Sigma I) :
    P.birth d p = ∑ i ∈ p.support, p i • P.source d i := by
  show (Finsupp.linearCombination ℚ (P.source d)) p =
    ∑ i ∈ p.support, p i • P.source d i
  rw [Finsupp.linearCombination_apply]
  rfl

/-- **Finite-support source theorem (address-set form).** A finite
address set `S` with coefficients `f` is realized by the birth as the
finite source-letter sum over `S`. The proof mirrors the corpus
pattern of `birth_of_holePacket` (:125-130). -/
theorem birth_covers_finset (d : D) (S : Finset I) (f : I → ℚ) :
    P.birth d (∑ i ∈ S, Finsupp.single i (f i)) =
      ∑ i ∈ S, f i • P.source d i := by
  classical
  simp [Program.birth, map_sum]

/-- **Finite-support source theorem (packet-set form).** A finite
set of packets is realized by the finite sum of the individual born
packets (birth is an actual linear map, :61). -/
theorem birth_covers_packet_finset (d : D) (T : Finset (Sigma I)) :
    P.birth d (∑ q ∈ T, q) = ∑ q ∈ T, P.birth d q := by
  classical
  simp [map_sum]

/-- **The extracted source's birth covers the packet.** The owner's
source extraction `extract_source` (:112-117), restated: the source
recovered from the fold step's new wave is exactly the birth of the
state's packet, realized as the finite source-letter sum over that
packet's support. One application of :112 composed with
`birth_covers_packet`. -/
theorem extract_source_covers_packet (d : D) (x : State I A) :
    (P.nativeStep d x).2.2 - P.nativeFold d x.2.2 - x.2.1 =
      ∑ i ∈ x.1.support, x.1 i • P.source d i := by
  rw [P.extract_source d x]
  exact P.birth_covers_packet d x.1

/-! ## 2. The support-existence law -/

/-- **The state's image through the fold decomposes through a
finitely-supported packet.** The new wave of one fold step is the
old folded current wave, plus the reserve, plus the born finite
packet over the state's own finite support. -/
theorem dfold_state_decomposition (d : D) (x : State I A) :
    (P.nativeStep d x).2.2 = P.nativeFold d x.2.2 + x.2.1 +
      ∑ i ∈ x.1.support, x.1 i • P.source d i := by
  show P.nativeFold d x.2.2 + x.2.1 + P.birth d x.1 =
    P.nativeFold d x.2.2 + x.2.1 +
      ∑ i ∈ x.1.support, x.1 i • P.source d i
  rw [P.birth_covers_packet d x.1]

/-- **D-fold support existence.** For every state x, every schedule,
every depth N and every fold choice d there EXISTS a finite support
(a `Finset I` of addresses) S such that the run's source packet is
supported on S and the birth realizes that packet as the finite
source-letter sum over S. The witness is the initial packet's own
finite support: by `run_permanent` (:176, the iterated
`source_permanent` :83) the source sector never changes along the
run, so one finite support serves every depth. This is the honest
form of the header law "each actual cycle computation uses finite
support" — the carrier `Sigma I = I →₀ ℚ` (:31) is finite-support by
construction, so no separate finiteness assumption is required. -/
theorem dfold_support_existence (schedule : ℕ → D) (x : State I A)
    (N : ℕ) (d : D) :
    ∃ S : Finset I,
      (P.nativeRun schedule x N).1.support ⊆ S ∧
      P.birth d (P.nativeRun schedule x N).1 =
        ∑ i ∈ S, (P.nativeRun schedule x N).1 i • P.source d i := by
  refine ⟨x.1.support, ?_, ?_⟩
  · rw [P.run_permanent schedule x N]
    exact Finset.Subset.rfl
  · rw [P.run_permanent schedule x N]
    exact P.birth_covers_packet d x.1

/-! ## 3. The N-cohomology bridge -/

/-- **N-cohomology bridge (support form).** The hole packet (:121)
of an N-shape is a finite packet of addresses; its birth realizes it
over a finite support — `birth_covers_packet` applied to the packet
whose birth `birth_of_holePacket` (:125) computes. -/
theorem dfold_holePacket_support_existence (d : D)
    (s : GSTNCohomology.NShape)
    (label : Fin s.holes → I)
    (c : GSTNCohomologyV3.HoleCoordinates s) :
    ∃ S : Finset I,
      (holePacket s label c).support ⊆ S ∧
      P.birth d (holePacket s label c) =
        ∑ i ∈ S, (holePacket s label c) i • P.source d i := by
  exact ⟨(holePacket s label c).support, Finset.Subset.rfl,
    P.birth_covers_packet d _⟩

/-- **Every N-shape's hole packet has a D-fold-born source.** The
composed existence: for each N-shape, each labeling of its holes by
D-fold addresses, and each independent hole-coordinate vector, there
is an actual native source z — the birth of the hole packet — and it
is exactly the labeled finite sum of source letters. One application
of `birth_of_holePacket` (:125): the N-cohomology shapes are
connected to the D-fold sources by the owner's packet construction. -/
theorem dfold_nshape_source_exists (d : D)
    (s : GSTNCohomology.NShape)
    (label : Fin s.holes → I)
    (c : GSTNCohomologyV3.HoleCoordinates s) :
    ∃ z : A, P.birth d (holePacket s label c) = z ∧
      z = ∑ j : Fin s.holes, c j • P.source d (label j) := by
  refine ⟨∑ j : Fin s.holes, c j • P.source d (label j),
    P.birth_of_holePacket d s label c, rfl⟩

/-! ## 4. The recursion face: fold stability of the support sector -/

/-- **Support permanence (one step).** The fold step preserves the
source sector definitionally, hence the support Finset of the
state's packet is invariant under `nativeStep` (:70). One
application of `source_permanent` (:83), restated as the
support-permanence law. -/
theorem dfold_support_permanence (d : D) (x : State I A) :
    (P.nativeStep d x).1.support = x.1.support := by
  rw [P.source_permanent d x]

/-- **Support permanence (whole run).** The support of the source
packet is invariant under the entire scheduled iteration (:160).
Via `run_permanent` (:176). -/
theorem dfold_support_permanence_run (schedule : ℕ → D)
    (x : State I A) (N : ℕ) :
    (P.nativeRun schedule x N).1.support = x.1.support := by
  rw [P.run_permanent schedule x N]

/-- **Uniform support stability.** The support-existence law is
STABLE under the fold iteration: one single finite support S serves
every depth N and every fold choice d simultaneously, with the
birth realizing the run's packet over S. Strengthening of
`dfold_support_existence` by permanence (:83, :176). -/
theorem dfold_support_stability (schedule : ℕ → D) (x : State I A) :
    ∃ S : Finset I, ∀ (N : ℕ) (d : D),
      (P.nativeRun schedule x N).1.support ⊆ S ∧
      P.birth d (P.nativeRun schedule x N).1 =
        ∑ i ∈ S, (P.nativeRun schedule x N).1 i • P.source d i := by
  refine ⟨x.1.support, fun N d => ?_⟩
  rw [P.run_permanent schedule x N]
  exact ⟨Finset.Subset.rfl, P.birth_covers_packet d x.1⟩

/-- **The recursion square preserves the source sector.** The
naturality square `step_square` (:79) carries the permanent packet of
the native face to the Betti face: the class state's fold step
retains exactly the same source packet. -/
theorem dfold_betti_source_permanence (d : D) (x : State I A) :
    (P.bettiStep d (P.classState x)).1 = x.1 := by
  calc
    (P.bettiStep d (P.classState x)).1 = (P.classState (P.nativeStep d x)).1 := by
      rw [← P.step_square d x]
    _ = (P.nativeStep d x).1 := rfl
    _ = x.1 := P.source_permanent d x

end Program

/-! ## Receipts -/

#check @Program.birth_covers_packet
#check @Program.birth_covers_finset
#check @Program.birth_covers_packet_finset
#check @Program.extract_source_covers_packet
#check @Program.dfold_state_decomposition
#check @Program.dfold_support_existence
#check @Program.dfold_holePacket_support_existence
#check @Program.dfold_nshape_source_exists
#check @Program.dfold_support_permanence
#check @Program.dfold_support_permanence_run
#check @Program.dfold_support_stability
#check @Program.dfold_betti_source_permanence

#print axioms Program.birth_covers_packet
#print axioms Program.birth_covers_finset
#print axioms Program.birth_covers_packet_finset
#print axioms Program.extract_source_covers_packet
#print axioms Program.dfold_state_decomposition
#print axioms Program.dfold_support_existence
#print axioms Program.dfold_holePacket_support_existence
#print axioms Program.dfold_nshape_source_exists
#print axioms Program.dfold_support_permanence
#print axioms Program.dfold_support_permanence_run
#print axioms Program.dfold_support_stability
#print axioms Program.dfold_betti_source_permanence

end GSTPersistentDFold
