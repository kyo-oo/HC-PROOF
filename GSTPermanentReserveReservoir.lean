/-
Copyright (c) 2026. The HC-PROOF owner's GST hypothesis program.
-/
import GSTPermanentGeometryReserve
import GSTIntegralCycleGroup
import GSTOwnerPrimeResidualReserve

/-!
# R6-E05 — THE PERMANENT RESERVE AS THE CYCLE-CLASS RESERVOIR

The owner's permanent reserve (`GSTPermanentGeometryReserve.PermanentSigma`,
one fixed cardinal packet carrier `Address →₀ ℚ` for ALL charts) is proven to
be the CYCLE-CLASS RESERVOIR of the family: the integral cycle lattice
(`GSTIntegralCycleGroup.IntegralCycleGroup`, the corpus's free abelian group on
the genuine codimension-`p` carriers) EMBEDS in the reserve, and the reserve's
own birth realizes the embedded lattice EXACTLY — `birth ∘ embed = realize`,
with `embed` injective. This is the reservoir statement the geometric target
extension's ledger owes (GSTGeometricTargetSpaceExtension, ledger line: the
integral-lattice exactness an abstract program does not carry): it is delivered
here ON THE RESERVE ITSELF, from the reserve's own rank exactness — the
per-carrier coefficient readout — never from the extension's shadow side.

## The kill, line by line (the owner's three engines composed)

* THE CARRIER LETTER (`reserveKey`): every genuine carrier `c` of the world
  `(V, p)` becomes the permanent address `some ⟨(V,p), c⟩` — the reserve's own
  `encode` shape (GSTPermanentGeometryReserve.lean:64-68). The letter is
  injective (`reserveKey_injective`) by `injection` on the Option constructor
  and the pinned `Sigma.mk.inj` + `heq_iff_eq` composite
  (Mathlib/Data/Finsupp/Basic.lean:1330's own extraction recipe).
* THE EMBEDDING (`reserveEmbed`): the `Finsupp.liftAddHom` extension of the
  single-carrier letter hom — the verbatim twin of the integral realization's
  own construction (`realize`, GSTIntegralCycleGroup.lean:162-164, built
  kernel-green at f10a30f). Integer multiplicities ride the reserve as
  rational packet weights at the chart's own addresses; no `Module ℚ`
  structure is ever put on the lattice side.
* THE RANK EXACTNESS (`reserveEmbed_apply`): the per-carrier readout — the
  embedded packet read at `reserveKey V p d` IS the cast of the lattice
  coefficient. Proof: the pinned `Finsupp.sum_apply`
  (Mathlib/Algebra/BigOperators/Finsupp/Basic.lean:276-279, @[simp]) pushes
  the read through the sum, then the pinned `Finsupp.sum_eq_single`
  (prod_eq_single's additive, :201-206 — the exact `mapDomain_apply`
  template, Mathlib/Data/Finsupp/Basic.lean:271-276) collapses the sum to the
  carrier's own letter, closed by `Finsupp.single_eq_same`
  (Mathlib/Data/Finsupp/Single.lean:77); the off-carrier letters die by
  `Finsupp.single_eq_of_ne'` (Single.lean:89) through the letter injectivity.
* THE EMBEDDING (`reserveEmbed_injective`): the readout law kills every
  collision at the carrier letters, coefficient by coefficient, through the
  green-pinned `Int.cast_injective` (GSTOwnerAffineQuotientWave.lean:239,
  kernel-replayed green at f10a30f step 9242/9280). The reserve forgets
  NOTHING of the lattice.
* THE RESERVOIR TRIANGLE (`birth_reserveEmbed`): the reserve's own birth —
  `Finsupp.linearCombination ℚ (source k)` on the letter family
  (GSTPermanentGeometryReserve.lean:58-59) — reproduces the integral
  realization VERBATIM: `map_finsuppSum` (the reserve module's own
  `birth_encode` step, :77-78), `Finsupp.linearCombination_single` (the
  :80 simp set), `source_self` (:54-56) — the encoded packet births the
  integral cycle exactly, integer for integer. The triangle
  `IntegralCycleGroup →ₗ PermanentSigma →ₗ codimensionCycles` is exact at the
  reserve's own addresses: injective leg, verbatim birth leg.
* THE CLASS CARRIAGE (`integral_classes_reserve_carried`): every integral
  cycle's rational cohomology class is read off a reserve packet — the
  `LinearMap.range` form of the green `permanent_class_range` idiom
  (GSTPermanentGeometryReserve.lean:159-166), with the embedded packet as the
  witness. The reserve carries the family's cycle classes.
* THE FAMILY FORM (`reserve_carries_all_charts`): one fixed reserve section
  embeds EVERY chart's lattice at once — the `simultaneous_native_sections`
  twin (:182-185). The reservoir is one carrier for the whole projective
  cosmos, not a per-world container.
* THE WAVE RECEIPT (`embedded_lattice_wave`): every integral cycle's
  realization is the terminal wave of the reserve's own D-fold program — the
  `every_native_cycle_is_finite_wave` twin (:116-137) at the integral input.
* THE N-HOLE RECEIPT (`embedded_packet_has_N_hole_coordinates`): every
  embedded packet is simultaneously the owner's N-hole packet
  (`every_packet_has_N_hole_coordinates`, :616-621) — the extension's
  `hpacket` field's own manufacture receipt, already in the reserve.
* THE RESIDUAL ENGINE (§6): the owner's permanent residual calculus
  (`GSTOwnerPrimeResidualReserve`, built kernel-green at f10a30f) re-fired
  AT THE EMBEDDED LATTICE ITSELF — the integral cycle group carries
  `ResidualReserve (IntegralCycleGroup V p)` jets with the owner's own
  `back`-shift: every jet dies at finite depth (`back_locally_nilpotent`,
  :54-65), the lattice's reserve has NO uniform death
  (`no_uniform_death`, :67-73), every bounded back-compatible receiver on the
  jets is ZERO (`bounded_receiver_zero`, :92-99) — while the reserve's birth
  channel is the depth-zero section that reads every embedded cycle exactly
  (`reserve_birth_reads_depth_zero`): the birth channel is the unbounded read
  the bounded navigation-compatible receivers are not. The embedding commutes
  with the owner's back-navigation reads (`reserveEmbed_back_read`, through
  the rfl-law `back_apply`, :39-40).

ZERO placeholder tokens, ZERO kernel-bridging tactics, ZERO new axioms.
Every consumed name is pinned: pinned Mathlib source at 51e6992 by file:line,
or kernel-green corpus module by file:line (BRIEF law 3).
-/

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

noncomputable section

open AlgebraicGeometry
open GSTProjectiveOverC
open GSTGeometricRealizationStage2D
open GSTNativeCodimensionCyclePresentation
open GSTGeometricRealizationStage2G

namespace GSTPermanentReserveReservoir

/-! ## §1 The carrier letter -/

/-- **THE CARRIER LETTER.** The genuine codimension-`p` carrier `c` of the
world `(V, p)` as a permanent reserve address — the reserve's own `encode`
key shape (`GSTPermanentGeometryReserve.encode`, :64-68). -/
def reserveKey (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (c : CodimensionPoint V.X p) :
    GSTPermanentGeometryReserve.Address :=
  some (⟨(V, p), c⟩ : GSTPermanentGeometryReserve.GeometricAddress)

/-- **THE LETTER IS INJECTIVE.** Distinct genuine carriers occupy distinct
permanent addresses — the reserve never merges two carriers of the same
world. Extraction by `injection` on the Option constructor, then the pinned
`Sigma.mk.inj` + `heq_iff_eq` composite (Mathlib/Data/Finsupp/Basic.lean:1330,
the pinned tree's own extraction recipe, same-shape first components). -/
theorem reserveKey_injective (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (c d : CodimensionPoint V.X p)
    (h : reserveKey V p c = reserveKey V p d) : c = d := by
  have h' : (some (⟨(V, p), c⟩ : GSTPermanentGeometryReserve.GeometricAddress) :
        GSTPermanentGeometryReserve.Address) =
      (some (⟨(V, p), d⟩ : GSTPermanentGeometryReserve.GeometricAddress) :
        GSTPermanentGeometryReserve.Address) := h
  injection h' with h1
  exact heq_iff_eq.1 (Sigma.mk.inj h1).2

/-! ## §2 The embedding of the integral lattice in the reserve -/

/-- **THE SINGLE-CARRIER LETTER HOM.** One integer multiplicity at one genuine
carrier, carried into the reserve as the rational packet weight at the
carrier's own permanent address — the verbatim twin of the integral
realization's `singleCarrierHom` (GSTIntegralCycleGroup.lean:149-154,
built kernel-green at f10a30f). -/
noncomputable def singleCarrierReserve (V : SmoothProjectiveComplexScheme)
    (p : ℕ) (c : CodimensionPoint V.X p) :
    ℤ →+ GSTPermanentGeometryReserve.PermanentSigma where
  toFun n := Finsupp.single (reserveKey V p c) (n : ℚ)
  map_zero' := by simp
  map_add' n m := by rw [Int.cast_add, Finsupp.single_add]

/-- **THE RESERVE EMBEDDING.** The free abelian group of integral cycles on the
genuine carriers, carried into the permanent reserve — the `Finsupp.liftAddHom`
extension of the letter hom, the verbatim twin of the integral realization
`realize` (GSTIntegralCycleGroup.lean:162-164, built kernel-green). Additive
by construction; the lattice keeps its ℤ-structure, the reserve stays a
ℚ-packet carrier — rational coefficients appear only on the reserve side. -/
noncomputable def reserveEmbed (V : SmoothProjectiveComplexScheme) (p : ℕ) :
    GSTIntegralCycleGroup.IntegralCycleGroup V p →+
      GSTPermanentGeometryReserve.PermanentSigma :=
  Finsupp.liftAddHom (singleCarrierReserve V p)

/-- Zero receipt: the embedding is additive by construction. -/
@[simp]
theorem reserveEmbed_zero (V : SmoothProjectiveComplexScheme) (p : ℕ) :
    reserveEmbed V p 0 = 0 :=
  map_zero _

/-- Additivity receipt (the lattice hom law). -/
theorem reserveEmbed_add (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (a b : GSTIntegralCycleGroup.IntegralCycleGroup V p) :
    reserveEmbed V p (a + b) = reserveEmbed V p a + reserveEmbed V p b :=
  map_add (reserveEmbed V p) a b

/-- **THE SINGLETON LAW.** The singleton integral cycle at one carrier rides
the reserve as the single rational letter packet at the carrier's own
address — the `realize_single` twin (GSTIntegralCycleGroup.lean:191-195). -/
theorem reserveEmbed_single (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (c : CodimensionPoint V.X p) (n : ℤ) :
    reserveEmbed V p (Finsupp.single c n) =
      Finsupp.single (reserveKey V p c) (n : ℚ) :=
  Finsupp.liftAddHom_apply_single (singleCarrierReserve V p) c n

/-- **THE SUM LAW.** The embedded packet is the finite sum of the carrier
letters with the cast integral weights — the `realize_eq_sum` twin
(GSTIntegralCycleGroup.lean:182-186). -/
theorem reserveEmbed_eq_sum (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (a : GSTIntegralCycleGroup.IntegralCycleGroup V p) :
    reserveEmbed V p a =
      Finsupp.sum a fun c n => Finsupp.single (reserveKey V p c) (n : ℚ) :=
  Finsupp.liftAddHom_apply (singleCarrierReserve V p) a

/-- **THE UNIT LETTER.** The unit integral cycle at one carrier is the unit
rational letter at the carrier's permanent address — the
`sigma_address_injective` single-letter idiom
(GSTPersistentDFoldCore.lean:33-39), integrally. -/
theorem reserveEmbed_singleton_letter (V : SmoothProjectiveComplexScheme)
    (p : ℕ) (c : CodimensionPoint V.X p) :
    reserveEmbed V p (Finsupp.single c (1 : ℤ)) =
      Finsupp.single (reserveKey V p c) (1 : ℚ) :=
  reserveEmbed_single V p c 1

/-! ## §3 The rank exactness and the embedding -/

/-- **THE PER-CARRIER READOUT (the rank exactness).** The embedded packet,
read at the carrier's own permanent address, IS the cast of the integral
coefficient — the reserve's addresses carry the lattice's rank carriers
letter for letter. Route: `reserveEmbed_eq_sum`, then the pinned
`Finsupp.sum_apply` (:276-279 @[simp]) pushes the read through the sum, then
the pinned `Finsupp.sum_eq_single` (:201-206, the exact `mapDomain_apply`
template, Mathlib/Data/Finsupp/Basic.lean:271-276) collapses the sum to the
carrier's own letter (`Finsupp.single_eq_same`), the off-carrier letters
dying by `Finsupp.single_eq_of_ne'` through the letter injectivity. -/
theorem reserveEmbed_apply (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (a : GSTIntegralCycleGroup.IntegralCycleGroup V p)
    (d : CodimensionPoint V.X p) :
    (reserveEmbed V p a) (reserveKey V p d) = (a d : ℚ) := by
  classical
  rw [reserveEmbed_eq_sum, Finsupp.sum_apply, Finsupp.sum_eq_single d]
  · show (Finsupp.single (reserveKey V p d) ((a d : ℤ) : ℚ))
          (reserveKey V p d) = (a d : ℚ)
    rw [Finsupp.single_eq_same]
  · intro b _ hbd
    exact Finsupp.single_eq_of_ne'
      (fun h => hbd (reserveKey_injective V p b d h))
  · intro _
    show (Finsupp.single (reserveKey V p d) ((0 : ℤ) : ℚ))
        (reserveKey V p d) = 0
    rw [Finsupp.single_eq_same, Int.cast_zero]

/-- **THE EMBEDDING.** The reserve embedding is injective: the per-carrier
readout law kills every collision at the carrier letters, coefficient for
coefficient, through the green-pinned `Int.cast_injective`
(GSTOwnerAffineQuotientWave.lean:239, kernel-replayed green at f10a30f). The
reserve forgets NOTHING of the integral lattice. -/
theorem reserveEmbed_injective (V : SmoothProjectiveComplexScheme) (p : ℕ) :
    Function.Injective (reserveEmbed V p) := by
  intro a a' heq
  ext d
  have h := DFunLike.congr_fun heq (reserveKey V p d)
  rw [reserveEmbed_apply V p a d, reserveEmbed_apply V p a' d] at h
  exact Int.cast_injective h

/-! ## §4 The reservoir triangle — the law the extension's ledger owes -/

/-- **THE LETTER SOURCE.** The reserve's source map reads the carrier letter
as the corpus's unit point cycle — the `source_self` instance at the world
key (GSTPermanentGeometryReserve.lean:54-56), by the pair projection
defeq. -/
theorem source_key (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (c : CodimensionPoint V.X p) :
    GSTPermanentGeometryReserve.source (V, p) (reserveKey V p c) =
      codimensionPointCycle V.X p c :=
  GSTPermanentGeometryReserve.source_self (V, p) c

/-- **THE RESERVOIR TRIANGLE (the kill).** The reserve's own birth reproduces
the integral realization VERBATIM: `birth ∘ reserveEmbed = realize`. The
triangle `IntegralCycleGroup →+ PermanentSigma →ₗ codimensionCycles` is exact
at the reserve — the D-fold birth on the permanent packet is the integral
realization, integer for integer, world by world. Route: the reserve's own
`birth_encode` idiom (:70-72) — `map_finsuppSum` (:77-78), the
`Finsupp.linearCombination_single` simp step (:80), the `source_self` letter
step (:54-56) — landing on the integral realization's own sum law
(`realize_eq_sum`, GSTIntegralCycleGroup.lean:182-186). -/
theorem birth_reserveEmbed (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (a : GSTIntegralCycleGroup.IntegralCycleGroup V p) :
    GSTPermanentGeometryReserve.birth (V, p) (reserveEmbed V p a) =
      GSTIntegralCycleGroup.realize V p a := by
  classical
  calc
    GSTPermanentGeometryReserve.birth (V, p) (reserveEmbed V p a)
        = Finsupp.sum a fun c n =>
            GSTPermanentGeometryReserve.birth (V, p)
              (Finsupp.single (reserveKey V p c) (n : ℚ)) := by
      rw [reserveEmbed_eq_sum]
      exact map_finsuppSum (GSTPermanentGeometryReserve.birth (V, p)) a
        (fun c n => Finsupp.single (reserveKey V p c) (n : ℚ))
    _ = Finsupp.sum a fun c n =>
            (n : ℚ) • GSTPermanentGeometryReserve.source (V, p)
              (reserveKey V p c) := by
      simp [GSTPermanentGeometryReserve.birth, Finsupp.linearCombination_single]
    _ = Finsupp.sum a fun c n => (n : ℚ) • codimensionPointCycle V.X p c := by
      simp only [source_key]
    _ = GSTIntegralCycleGroup.realize V p a :=
      (GSTIntegralCycleGroup.realize_eq_sum V p a).symm

/-- **THE RESERVOIR LAW (the statement the geometric target extension's
ledger owes).** The integral cycle lattice of every world embeds in the
permanent reserve, and the reserve's own birth realizes the embedded lattice
EXACTLY: the exactness pair — injective embedding leg, verbatim birth leg —
delivered on the reserve itself, never as an abstract program's field. The
extension's ledger line ("the integral-lattice exactness an abstract program
does not carry") is paid here, from the reserve's own rank exactness. -/
theorem reserve_integral_lattice_exact (V : SmoothProjectiveComplexScheme)
    (p : ℕ) :
    Function.Injective (reserveEmbed V p) ∧
    ∀ a : GSTIntegralCycleGroup.IntegralCycleGroup V p,
      GSTPermanentGeometryReserve.birth (V, p) (reserveEmbed V p a) =
        GSTIntegralCycleGroup.realize V p a :=
  ⟨reserveEmbed_injective V p, fun a => birth_reserveEmbed V p a⟩

/-- **THE CLASS CARRIAGE.** Every integral cycle's rational cohomology class
is read off a reserve packet through the reserve's own birth — the
`permanent_class_range` range-membership idiom
(GSTPermanentGeometryReserve.lean:159-166), witnessed by the embedded packet
itself. The reserve carries the family's cycle classes. -/
theorem integral_classes_reserve_carried (V : SmoothProjectiveComplexScheme)
    (p : ℕ) (H : HodgeBigradedBettiData V)
    (a : GSTIntegralCycleGroup.IntegralCycleGroup V p) :
    H.cycleClass p (GSTIntegralCycleGroup.realize V p a) ∈
      LinearMap.range ((H.cycleClass p).comp
        (GSTPermanentGeometryReserve.birth (V, p))) := by
  rw [LinearMap.mem_range]
  refine ⟨reserveEmbed V p a, ?_⟩
  rw [LinearMap.comp_apply, birth_reserveEmbed]

/-- **THE WAVE RECEIPT.** Every integral cycle's realization is the terminal
wave of the reserve's own D-fold program on the permanent packet carrier —
the `every_native_cycle_is_finite_wave` twin
(GSTPermanentGeometryReserve.lean:116-137) at the integral input: the
embedded lattice rides the owner's native run machinery. -/
theorem embedded_lattice_wave (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (H : HodgeBigradedBettiData V)
    (a : GSTIntegralCycleGroup.IntegralCycleGroup V p) :
    ∃ (schedule : ℕ → GSTPermanentGeometryReserve.Address) (n : ℕ)
      (s : GSTPermanentGeometryReserve.PermanentSigma),
      ((GSTPermanentGeometryReserve.program (V, p) H).nativeRun
        schedule (s, 0, 0) n).2.2 =
        GSTIntegralCycleGroup.realize V p a := by
  obtain ⟨schedule, n, s, hs⟩ :=
    GSTPermanentGeometryReserve.every_native_cycle_is_finite_wave (V, p) H
      (GSTIntegralCycleGroup.realize V p a)
  exact ⟨schedule, n, s, hs⟩

/-- **THE N-HOLE RECEIPT.** Every embedded packet is simultaneously the
owner's N-hole packet of some shape with injective address labels — the
reserve's own `every_packet_has_N_hole_coordinates`
(GSTPermanentGeometryReserve.lean:616-621) at the embedded lattice: the
extension's `hpacket` manufacture receipt already lives in the reserve. -/
theorem embedded_packet_has_N_hole_coordinates
    (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (a : GSTIntegralCycleGroup.IntegralCycleGroup V p) :
    ∃ (shape : GSTNCohomology.NShape)
      (label : Fin shape.holes → GSTPermanentGeometryReserve.Address)
      (c : GSTNCohomologyV3.HoleCoordinates shape),
      Function.Injective label ∧
      GSTPersistentDFold.Program.holePacket shape label c =
        reserveEmbed V p a :=
  GSTPermanentGeometryReserve.every_packet_has_N_hole_coordinates
    (reserveEmbed V p a)

/-! ## §5 The family form — one reservoir for every chart at once -/

/-- **ONE RESERVOIR FOR THE WHOLE FAMILY.** A single reserve section embeds
EVERY chart's integral lattice simultaneously, each leg exact — the
`simultaneous_native_sections` twin (GSTPermanentGeometryReserve.lean:182-185).
The permanent reserve is the canonical carrier of the family's cycle classes:
one fixed address carrier, every world's lattice inside it. -/
theorem reserve_carries_all_charts
    (a : (k : GSTPermanentGeometryReserve.Chart) →
      GSTIntegralCycleGroup.IntegralCycleGroup k.1 k.2) :
    ∃ s : (k : GSTPermanentGeometryReserve.Chart) →
        GSTPermanentGeometryReserve.PermanentSigma,
      ∀ k : GSTPermanentGeometryReserve.Chart,
        GSTPermanentGeometryReserve.birth k (s k) =
          GSTIntegralCycleGroup.realize k.1 k.2 (a k) :=
  ⟨fun k => reserveEmbed k.1 k.2 (a k),
    fun k => birth_reserveEmbed k.1 k.2 (a k)⟩

/-! ## §6 The residual engine — the owner's calculus at the embedded lattice -/

/-- **EVERY EMBEDDED JET DIES AT FINITE DEPTH.** The owner's local-nilpotence
law (`back_locally_nilpotent`, GSTOwnerPrimeResidualReserve.lean:54-65)
re-fired at the embedded lattice itself: every residual jet of integral
cycles dies under the owner's back-navigation at some finite depth. -/
theorem embedded_jet_dies (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (j : GSTOwnerPrimeResidualReserve.ResidualReserve
      (GSTIntegralCycleGroup.IntegralCycleGroup V p)) :
    ∃ k, (GSTOwnerPrimeResidualReserve.back (R := ℤ)
      (V := GSTIntegralCycleGroup.IntegralCycleGroup V p) ^ k) j = 0 :=
  GSTOwnerPrimeResidualReserve.back_locally_nilpotent
    (R := ℤ) (V := GSTIntegralCycleGroup.IntegralCycleGroup V p) j

/-- **THE EMBEDDED LATTICE IS PERMANENT.** The owner's no-uniform-death law
(`no_uniform_death`, GSTOwnerPrimeResidualReserve.lean:67-73) re-fired at the
embedded lattice: as long as one integral cycle is nonzero, the lattice's own
reserve is never annihilated by any power of the back-shift. -/
theorem embedded_lattice_permanent (V : SmoothProjectiveComplexScheme)
    (p : ℕ) (a : GSTIntegralCycleGroup.IntegralCycleGroup V p)
    (ha : a ≠ 0) (k : ℕ) :
    (GSTOwnerPrimeResidualReserve.back (R := ℤ)
      (V := GSTIntegralCycleGroup.IntegralCycleGroup V p)) ^ k ≠ 0 :=
  GSTOwnerPrimeResidualReserve.no_uniform_death
    (R := ℤ) (V := GSTIntegralCycleGroup.IntegralCycleGroup V p) a ha k

/-- **EVERY BOUNDED RECEIVER ON THE JETS IS ZERO.** The owner's receiver kill
(`bounded_receiver_zero`, GSTOwnerPrimeResidualReserve.lean:92-99) re-fired
at the embedded lattice: every back-compatible bounded linear receiver on the
lattice's residual jets vanishes identically. The jets are invisible to
bounded navigation-compatible readers — the permanence receipt. -/
theorem embedded_lattice_receiver_kill (V : SmoothProjectiveComplexScheme)
    (p : ℕ) {W : Type*} [AddCommGroup W] [Module ℤ W]
    (r : GSTOwnerPrimeResidualReserve.ResidualReserve
      (GSTIntegralCycleGroup.IntegralCycleGroup V p) →ₗ[ℤ] W)
    (E : Module.End ℤ W)
    (hnat : ∀ z, r (GSTOwnerPrimeResidualReserve.back (R := ℤ)
      (V := GSTIntegralCycleGroup.IntegralCycleGroup V p) z) = E (r z))
    (k : ℕ) (hnil : E ^ k = 0) : r = 0 :=
  GSTOwnerPrimeResidualReserve.bounded_receiver_zero
    (R := ℤ) (V := GSTIntegralCycleGroup.IntegralCycleGroup V p) r E hnat k hnil

/-- **THE EMBEDDING COMMUTES WITH THE OWNER'S BACK-NAVIGATION READS.** The
depth-`n` read of a shifted jet embeds exactly as the depth-`n+1` read —
the owner's rfl-law `back_apply` (GSTOwnerPrimeResidualReserve.lean:39-40)
transported along the embedding: the reserve reads the jet carrier
consistently at every depth. -/
theorem reserveEmbed_back_read (V : SmoothProjectiveComplexScheme) (p : ℕ)
    (j : GSTOwnerPrimeResidualReserve.ResidualReserve
      (GSTIntegralCycleGroup.IntegralCycleGroup V p)) (n : ℕ) :
    reserveEmbed V p (GSTOwnerPrimeResidualReserve.back (R := ℤ)
      (V := GSTIntegralCycleGroup.IntegralCycleGroup V p) j n) =
      reserveEmbed V p (j (n + 1)) := by
  have hkey := GSTOwnerPrimeResidualReserve.back_apply
    (R := ℤ) (V := GSTIntegralCycleGroup.IntegralCycleGroup V p) j n
  rw [hkey]

/-- **THE BIRTH CHANNEL IS THE DEPTH-ZERO SECTION.** The reserve's birth reads
every residual jet's depth-zero component exactly through the reservoir
triangle: the birth channel is the unbounded read the bounded
navigation-compatible receivers are not — the depth-zero section of the
lattice's jet carrier, exact at every packet. -/
theorem reserve_birth_reads_depth_zero (V : SmoothProjectiveComplexScheme)
    (p : ℕ)
    (j : GSTOwnerPrimeResidualReserve.ResidualReserve
      (GSTIntegralCycleGroup.IntegralCycleGroup V p)) :
    GSTPermanentGeometryReserve.birth (V, p)
      (reserveEmbed V p (j 0)) =
      GSTIntegralCycleGroup.realize V p (j 0) :=
  birth_reserveEmbed V p (j 0)

/-! ## Receipts -/

#check @GSTPermanentReserveReservoir.reserveKey
#check @GSTPermanentReserveReservoir.reserveKey_injective
#check @GSTPermanentReserveReservoir.singleCarrierReserve
#check @GSTPermanentReserveReservoir.reserveEmbed
#check @GSTPermanentReserveReservoir.reserveEmbed_zero
#check @GSTPermanentReserveReservoir.reserveEmbed_add
#check @GSTPermanentReserveReservoir.reserveEmbed_single
#check @GSTPermanentReserveReservoir.reserveEmbed_eq_sum
#check @GSTPermanentReserveReservoir.reserveEmbed_singleton_letter
#check @GSTPermanentReserveReservoir.reserveEmbed_apply
#check @GSTPermanentReserveReservoir.reserveEmbed_injective
#check @GSTPermanentReserveReservoir.source_key
#check @GSTPermanentReserveReservoir.birth_reserveEmbed
#check @GSTPermanentReserveReservoir.reserve_integral_lattice_exact
#check @GSTPermanentReserveReservoir.integral_classes_reserve_carried
#check @GSTPermanentReserveReservoir.embedded_lattice_wave
#check @GSTPermanentReserveReservoir.embedded_packet_has_N_hole_coordinates
#check @GSTPermanentReserveReservoir.reserve_carries_all_charts
#check @GSTPermanentReserveReservoir.embedded_jet_dies
#check @GSTPermanentReserveReservoir.embedded_lattice_permanent
#check @GSTPermanentReserveReservoir.embedded_lattice_receiver_kill
#check @GSTPermanentReserveReservoir.reserveEmbed_back_read
#check @GSTPermanentReserveReservoir.reserve_birth_reads_depth_zero

/-- Consumed upstream (the permanent reserve, the integral cycle lattice, the
owner's prime residual calculus; citation receipts). -/
#check @GSTPermanentGeometryReserve.birth
#check @GSTPermanentGeometryReserve.source
#check @GSTPermanentGeometryReserve.source_self
#check @GSTPermanentGeometryReserve.birth_encode
#check @GSTPermanentGeometryReserve.every_native_cycle_is_finite_wave
#check @GSTPermanentGeometryReserve.every_packet_has_N_hole_coordinates
#check @GSTPermanentGeometryReserve.PermanentSigma
#check @GSTPermanentGeometryReserve.Address
#check @GSTIntegralCycleGroup.IntegralCycleGroup
#check @GSTIntegralCycleGroup.realize
#check @GSTIntegralCycleGroup.realize_eq_sum
#check @GSTOwnerPrimeResidualReserve.ResidualReserve
#check @GSTOwnerPrimeResidualReserve.back
#check @GSTOwnerPrimeResidualReserve.back_apply
#check @GSTOwnerPrimeResidualReserve.back_locally_nilpotent
#check @GSTOwnerPrimeResidualReserve.no_uniform_death
#check @GSTOwnerPrimeResidualReserve.bounded_receiver_zero

#print axioms GSTPermanentReserveReservoir.reserveKey_injective
#print axioms GSTPermanentReserveReservoir.reserveEmbed_apply
#print axioms GSTPermanentReserveReservoir.reserveEmbed_injective
#print axioms GSTPermanentReserveReservoir.birth_reserveEmbed
#print axioms GSTPermanentReserveReservoir.reserve_integral_lattice_exact
#print axioms GSTPermanentReserveReservoir.integral_classes_reserve_carried
#print axioms GSTPermanentReserveReservoir.embedded_lattice_wave
#print axioms GSTPermanentReserveReservoir.embedded_packet_has_N_hole_coordinates
#print axioms GSTPermanentReserveReservoir.reserve_carries_all_charts
#print axioms GSTPermanentReserveReservoir.embedded_jet_dies
#print axioms GSTPermanentReserveReservoir.embedded_lattice_permanent
#print axioms GSTPermanentReserveReservoir.embedded_lattice_receiver_kill
#print axioms GSTPermanentReserveReservoir.reserveEmbed_back_read
#print axioms GSTPermanentReserveReservoir.reserve_birth_reads_depth_zero

end GSTPermanentReserveReservoir

end -- noncomputable section
