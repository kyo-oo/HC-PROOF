import Mathlib

/-
GLM-PROPOSED — ABSTRACT-LEAN-UNCHECKED (session 037, W33)
GLMS37W33.lean — live seeds and empty fibres (task E.33): pure ℚ-linear algebra.

Mathlib only (`import Mathlib`); no repository import. Written in a sandbox WITHOUT a Lean
toolchain: this file has never been compiled. No placeholders, no new axioms, no decision
procedures.

Abstract content. `F` is the rational cohomology of one chart in weight `2p`
(`RationalSingularCohomology H.analytification (2 * p)`), `U : Submodule ℚ F` the rational Hodge
fibre (`ClassicalHodgeFiber V H p = rationalHodgeSubspace (H.hodgeBigrading p)`), `C` the genuine
codimension-`p` cycles (`codimensionCycles V.X p`) and `cl : C →ₗ[ℚ] F` the cycle-class map
(`H.cycleClass p`).

(a) `cyclic_of_trivial_fiber`: in a trivial module (`⊤ = ⊥`) every sequence spans `⊤`; so
    `IsKrylovCyclic` holds for EVERY certificate at a chart whose fibre is `⊥`.
(b) `Cert U cl` mirrors `RealizedCorrespondenceKrylovCertificate` (word, word_hodge, seedCycle,
    seed_hodge; GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:51-62). With the zero
    cycle-class record (`LinearMap.range cl = ⊥`, BRIEF F4) every seed is `0`, every orbit is
    `{0}`, and no certificate spans a nonzero fibre; a cyclic certificate at a nonzero fibre
    needs a live seed (`cl X.seedCycle ≠ 0`). Hence the orbit law at a chart is EQUIVALENT to
    "fibre trivial OR (range cl ≠ ⊥ AND a cyclic certificate exists)", and for the zero record it
    holds exactly at the trivial fibres.
-/

namespace GLMS37W33

/-! ## (a) Empty fibres: cyclicity is automatic -/

section TrivialFiber

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- **Empty-fibre lemma.** In a trivial module every sequence is cyclic: its ℚ-span is `⊤`.
Applied to `M := ClassicalHodgeFiber V H p` this is `C.IsKrylovCyclic`
(`Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤`) for EVERY certificate `C` at a chart whose
rational Hodge fibre is `⊥`. -/
theorem cyclic_of_trivial_fiber [Subsingleton M] (orbit : ℕ → M) :
    Submodule.span ℚ (Set.range orbit) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  rw [Subsingleton.elim x (orbit 0)]
  exact Submodule.subset_span (Set.mem_range_self 0)

/-- `(⊤ : Submodule ℚ M) = ⊥` is exactly subsingleton-ness of the module. -/
theorem subsingleton_of_top_eq_bot (hM : (⊤ : Submodule ℚ M) = ⊥) : Subsingleton M :=
  ⟨fun x y => by
    have hx : x ∈ (⊥ : Submodule ℚ M) := by rw [← hM]; exact Submodule.mem_top
    have hy : y ∈ (⊥ : Submodule ℚ M) := by rw [← hM]; exact Submodule.mem_top
    rw [(Submodule.mem_bot ℚ).mp hx, (Submodule.mem_bot ℚ).mp hy]⟩

/-- The hypothesis form of the empty-fibre lemma: `(⊤ : Submodule ℚ M) = ⊥` makes every
sequence cyclic. -/
theorem cyclic_of_top_eq_bot (hM : (⊤ : Submodule ℚ M) = ⊥) (orbit : ℕ → M) :
    Submodule.span ℚ (Set.range orbit) = ⊤ := by
  haveI : Subsingleton M := subsingleton_of_top_eq_bot hM
  exact cyclic_of_trivial_fiber orbit

end TrivialFiber

/-! ## Bridge: the owner's subtype form and the `F`-form -/

section Bridge

variable {F : Type*} [AddCommGroup F] [Module ℚ F]

/-- For a sequence `v` of Hodge classes (the owner's `hodgeOrbit : ℕ → ClassicalHodgeFiber V H p`),
"spans the fibre inside `F`" is the same as "has span `⊤` in the subtype `↥U`", which is the
owner's `IsKrylovCyclic`. -/
theorem span_coe_eq_top_iff (U : Submodule ℚ F) (v : ℕ → U) :
    Submodule.span ℚ (Set.range (fun n => (v n : F))) = U ↔
      Submodule.span ℚ (Set.range v) = ⊤ := by
  have himg : U.subtype '' Set.range v = Set.range (fun n => (v n : F)) := by
    refine Set.ext fun y => ⟨?_, ?_⟩
    · intro hy
      obtain ⟨z, hz, rfl⟩ := (Set.mem_image _ _ _).mp hy
      obtain ⟨n, rfl⟩ := Set.mem_range.mp hz
      rw [Submodule.subtype_apply]
      exact ⟨n, rfl⟩
    · intro hy
      obtain ⟨n, rfl⟩ := Set.mem_range.mp hy
      exact (Set.mem_image _ _ _).mpr
        ⟨v n, Set.mem_range.mpr ⟨n, rfl⟩, Submodule.subtype_apply U (v n)⟩
  have hmap : Submodule.map U.subtype (Submodule.span ℚ (Set.range v)) =
      Submodule.span ℚ (Set.range (fun n => (v n : F))) := by
    rw [Submodule.map_span, himg]
  constructor
  · intro h
    refine Submodule.eq_top_iff'.2 fun x => ?_
    have hx : (x : F) ∈ Submodule.map U.subtype (Submodule.span ℚ (Set.range v)) := by
      rw [hmap, h]
      exact x.2
    obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp hx
    rw [Submodule.subtype_apply] at hxy
    have hyx : y = x := Subtype.ext hxy
    rw [hyx] at hy
    exact hy
  · intro h
    rw [← hmap, h, Submodule.map_top]
    exact Submodule.range_subtype U

end Bridge

/-! ## (b) Live seeds -/

section LiveSeed

variable {F C : Type*} [AddCommGroup F] [Module ℚ F] [AddCommGroup C] [Module ℚ C]

/-- Abstract `RealizedCorrespondenceKrylovCertificate V H p`
(GSTClassicalHodgeRealizedCorrespondenceKrylovFinale.lean:51-62): the word as a ℚ-linear
operator of the chart's rational cohomology, its Hodge preservation (`word_hodge`), the genuine
seed cycle (`seedCycle`) and the seed's Hodge property (`seed_hodge`). -/
structure Cert (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) where
  /-- The word, as a ℚ-linear operator of the rational cohomology of the chart. -/
  word : Module.End ℚ F
  /-- `word_hodge`: the word preserves the rational Hodge fibre. -/
  word_hodge : ∀ x ∈ U, word x ∈ U
  /-- `seedCycle`: a genuine codimension-`p` cycle. -/
  seedCycle : C
  /-- `seed_hodge`: the seed's cycle class is Hodge. -/
  seed_hodge : cl seedCycle ∈ U

/-- `hodgeOrbit`: the Krylov orbit of the seed under the word. -/
def orbit (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) (X : Cert U cl) (n : ℕ) : F :=
  (X.word ^ n) (cl X.seedCycle)

theorem orbit_zero (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) (X : Cert U cl) :
    orbit U cl X 0 = cl X.seedCycle := by
  simp only [orbit, pow_zero, Module.End.one_apply]

theorem orbit_succ (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) (X : Cert U cl) (n : ℕ) :
    orbit U cl X (n + 1) = X.word (orbit U cl X n) := by
  simp only [orbit, pow_succ', Module.End.mul_apply]

/-- `IsKrylovCyclic` (owner: `Submodule.span ℚ (Set.range C.hodgeOrbit) = ⊤`), written inside
`F`: the orbit spans the whole fibre `U`. By `span_coe_eq_top_iff` this is the owner's form. -/
def IsCyclic (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) (X : Cert U cl) : Prop :=
  Submodule.span ℚ (Set.range (orbit U cl X)) = U

/-- A certificate whose seed class is `0` has the zero orbit. -/
theorem orbit_eq_zero_of_zero_seed (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) (X : Cert U cl)
    (h0 : cl X.seedCycle = 0) : ∀ n, orbit U cl X n = 0 := by
  intro n
  induction n with
  | zero => rw [orbit_zero U cl X, h0]
  | succ n ih => rw [orbit_succ U cl X n, ih, map_zero]

/-- The zero orbit spans `⊥`. -/
theorem span_eq_bot_of_orbit_zero (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) (X : Cert U cl)
    (h : ∀ n, orbit U cl X n = 0) :
    Submodule.span ℚ (Set.range (orbit U cl X)) = ⊥ :=
  le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun n => by
    rw [h n]; exact Submodule.zero_mem ⊥)) bot_le

/-- **A zero seed never spans a nonzero fibre**: a Krylov orbit started at `0` is cyclic if and
only if the fibre is trivial. -/
theorem cyclic_iff_of_nonempty_fiber (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) (X : Cert U cl)
    (h0 : cl X.seedCycle = 0) : IsCyclic U cl X ↔ U = ⊥ := by
  have h := span_eq_bot_of_orbit_zero U cl X (orbit_eq_zero_of_zero_seed U cl X h0)
  constructor
  · intro hX
    have hX' : Submodule.span ℚ (Set.range (orbit U cl X)) = U := hX
    exact hX'.symm.trans h
  · intro hU
    show Submodule.span ℚ (Set.range (orbit U cl X)) = U
    exact h.trans hU.symm

/-- In a nonzero fibre no certificate with seed class `0` is cyclic. -/
theorem not_cyclic_of_zero_seed (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) (X : Cert U cl)
    (h0 : cl X.seedCycle = 0) (hU : U ≠ ⊥) : ¬ IsCyclic U cl X :=
  fun hX => hU ((cyclic_iff_of_nonempty_fiber U cl X h0).mp hX)

/-- The cycle-class range is `⊥` exactly when every genuine cycle has class `0`. -/
theorem range_eq_bot_iff (cl : C →ₗ[ℚ] F) : LinearMap.range cl = ⊥ ↔ ∀ c : C, cl c = 0 := by
  constructor
  · intro h c
    have hmem : cl c ∈ LinearMap.range cl := LinearMap.mem_range.mpr ⟨c, rfl⟩
    rw [h] at hmem
    exact (Submodule.mem_bot ℚ).mp hmem
  · intro h
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp hx
    rw [← hc, h c]

/-- **No live seed from the zero record**: if `LinearMap.range cl = ⊥` then every genuine cycle
class is `0`, hence every certificate's seed is `0`. -/
theorem no_live_seed_of_zero_range (cl : C →ₗ[ℚ] F) (h : LinearMap.range cl = ⊥) :
    ∀ c : C, cl c = 0 :=
  (range_eq_bot_iff cl).mp h

/-- **Zero record: every orbit is `{0}`.** -/
theorem zero_range_orbit_eq_singleton_zero (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F)
    (h : LinearMap.range cl = ⊥) (X : Cert U cl) : Set.range (orbit U cl X) = {0} := by
  have hzero := orbit_eq_zero_of_zero_seed U cl X (no_live_seed_of_zero_range cl h X.seedCycle)
  refine Set.ext fun y => ?_
  simp only [Set.mem_singleton_iff, Set.mem_range]
  constructor
  · intro hy
    obtain ⟨n, hn⟩ := hy
    rw [← hn]
    exact hzero n
  · intro hy
    refine ⟨0, ?_⟩
    rw [hzero 0]
    exact hy.symm

/-- A cyclic certificate at a nonzero fibre has a nonzero seed class. -/
theorem seed_ne_zero_of_cyclic (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) (X : Cert U cl)
    (hU : U ≠ ⊥) (hX : IsCyclic U cl X) : cl X.seedCycle ≠ 0 :=
  fun h0 => hU ((cyclic_iff_of_nonempty_fiber U cl X h0).mp hX)

/-- A live Hodge seed: a genuine cycle with nonzero Hodge class. -/
def LiveSeed (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) : Prop := ∃ c : C, cl c ∈ U ∧ cl c ≠ 0

/-- **A cyclic certificate needs a live seed.** -/
theorem liveSeed_of_cyclic (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) (X : Cert U cl)
    (hU : U ≠ ⊥) (hX : IsCyclic U cl X) : LiveSeed U cl :=
  ⟨X.seedCycle, X.seed_hodge, seed_ne_zero_of_cyclic U cl X hU hX⟩

/-- **Live seed ⟺ nonzero range** when the cycle-class map lands in Hodge classes (`cl`
restricted to Hodge classes: `h : ∀ c, cl c ∈ U`). -/
theorem liveSeed_iff_range_ne_bot (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F)
    (h : ∀ c : C, cl c ∈ U) : LiveSeed U cl ↔ LinearMap.range cl ≠ ⊥ := by
  constructor
  · intro hseed hr
    obtain ⟨c, -, hc⟩ := hseed
    exact hc (no_live_seed_of_zero_range cl hr c)
  · intro hr
    have hex : ∃ c : C, cl c ≠ 0 := Classical.byContradiction fun hcon =>
      hr ((range_eq_bot_iff cl).mpr fun c => Classical.byContradiction fun hc => hcon ⟨c, hc⟩)
    obtain ⟨c, hc⟩ := hex
    exact ⟨c, h c, hc⟩

/-- The zero certificate exists at every chart: zero word, zero seed cycle. -/
def zeroCert (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) : Cert U cl where
  word := 0
  word_hodge := fun x _ => by
    show (0 : F) ∈ U
    exact Submodule.zero_mem U
  seedCycle := 0
  seed_hodge := by
    show cl (0 : C) ∈ U
    rw [map_zero]
    exact Submodule.zero_mem U

/-- At a trivial fibre the zero certificate is cyclic. -/
theorem isCyclic_zeroCert_of_eq_bot (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) (hU : U = ⊥) :
    IsCyclic U cl (zeroCert U cl) :=
  (cyclic_iff_of_nonempty_fiber U cl (zeroCert U cl) (map_zero cl)).mpr hU

/-- The orbit law at a chart (`NativeGSTSingleFoldOrbitLaw V H p` at one `p`): some certificate
is cyclic. -/
def OrbitLaw (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) : Prop := ∃ X : Cert U cl, IsCyclic U cl X

/-- Empty fibres are discharged for free: the orbit law holds at every chart with `U = ⊥`. -/
theorem orbitLaw_of_eq_bot (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) (hU : U = ⊥) : OrbitLaw U cl :=
  ⟨zeroCert U cl, isCyclic_zeroCert_of_eq_bot U cl hU⟩

/-- **Zero record (BRIEF F4): the orbit law holds exactly at the trivial fibres**, hence fails
at every chart whose fibre is nonzero. -/
theorem orbitLaw_iff_of_zero_range (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F)
    (h : LinearMap.range cl = ⊥) : OrbitLaw U cl ↔ U = ⊥ := by
  constructor
  · intro hlaw
    obtain ⟨X, hX⟩ := hlaw
    by_contra hU
    exact seed_ne_zero_of_cyclic U cl X hU hX (no_live_seed_of_zero_range cl h X.seedCycle)
  · intro hU
    exact orbitLaw_of_eq_bot U cl hU

/-- **Trichotomy.** The orbit law at a chart holds iff the fibre is trivial, or the cycle-class
range is nonzero and some certificate is cyclic. -/
theorem orbitLaw_iff (U : Submodule ℚ F) (cl : C →ₗ[ℚ] F) :
    OrbitLaw U cl ↔ U = ⊥ ∨ (LinearMap.range cl ≠ ⊥ ∧ ∃ X : Cert U cl, IsCyclic U cl X) := by
  constructor
  · intro hlaw
    obtain ⟨X, hX⟩ := hlaw
    by_cases hU : U = ⊥
    · exact Or.inl hU
    · refine Or.inr ⟨fun hr => seed_ne_zero_of_cyclic U cl X hU hX
        (no_live_seed_of_zero_range cl hr X.seedCycle), X, hX⟩
  · intro h
    obtain hU | hrest := h
    · exact orbitLaw_of_eq_bot U cl hU
    · obtain ⟨-, hX⟩ := hrest
      exact hX

end LiveSeed

#print axioms cyclic_of_trivial_fiber
#print axioms subsingleton_of_top_eq_bot
#print axioms cyclic_of_top_eq_bot
#print axioms span_coe_eq_top_iff
#print axioms orbit_zero
#print axioms orbit_succ
#print axioms orbit_eq_zero_of_zero_seed
#print axioms span_eq_bot_of_orbit_zero
#print axioms cyclic_iff_of_nonempty_fiber
#print axioms not_cyclic_of_zero_seed
#print axioms range_eq_bot_iff
#print axioms no_live_seed_of_zero_range
#print axioms zero_range_orbit_eq_singleton_zero
#print axioms seed_ne_zero_of_cyclic
#print axioms liveSeed_of_cyclic
#print axioms liveSeed_iff_range_ne_bot
#print axioms isCyclic_zeroCert_of_eq_bot
#print axioms orbitLaw_of_eq_bot
#print axioms orbitLaw_iff_of_zero_range
#print axioms orbitLaw_iff

end GLMS37W33
