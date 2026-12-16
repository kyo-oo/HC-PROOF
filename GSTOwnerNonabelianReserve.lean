import GSTOwnerAffineQuotientWave

/-!
# GST noncommuting cardinal reserve and tagged source return

This module composes the owner's affine wave, native permanent reservoir,
and cross-world navigation. The first part constructs a finite free affine
address action from stabilizer charges, without a commutativity assumption
on the deck group. The second part keeps the actual cycle-class defect in
a tagged invariant channel instead of losing it under an untagged average.
Geometric quotient and Künneth comparison are recorded separately.
-/

noncomputable section
open scoped BigOperators
namespace GSTOwnerNonabelianReserve

section CosetWaves
variable {G A : Type*} [Group G] [AddCommGroup A]
variable (H : Subgroup G)

/-- Stabilizer charge deposited by the step g at address i. -/
def carry (g : G) (i : G ⧸ H) : G :=
  (g • i).out⁻¹ * g * i.out

theorem carry_mem (g : G) (i : G ⧸ H) : carry H g i ∈ H := by
  unfold carry
  rw [mul_assoc, ← QuotientGroup.eq]
  rw [QuotientGroup.out_eq']
  exact (MulAction.Quotient.mk_smul_out H g i).symm

/-- Noncommuting steps have an exact stabilizer cocycle, not an
assumption that their affine translations can be independently chosen. -/
theorem carry_mul (g h : G) (i : G ⧸ H) :
    carry H (g*h) i = carry H g (h • i) * carry H h i := by
  unfold carry
  rw [mul_smul]
  group

def stabilizerCarry (g : G) (i : G ⧸ H) : H :=
  ⟨carry H g i, carry_mem H g i⟩

theorem stabilizerCarry_mul (g h : G) (i : G ⧸ H) :
    stabilizerCarry H (g*h) i =
      stabilizerCarry H g (h • i) * stabilizerCarry H h i := by
  apply Subtype.ext
  exact carry_mul H g h i

def charge (χ : H →* Multiplicative A) (g : G) (i : G ⧸ H) : A :=
  Multiplicative.toAdd (χ (stabilizerCarry H g i))

theorem charge_mul (χ : H →* Multiplicative A) (g h : G) (i : G ⧸ H) :
    charge H χ (g*h) i = charge H χ g (h • i) + charge H χ h i := by
  unfold charge
  rw [stabilizerCarry_mul, map_mul]
  rfl

/-- Affine fold on an entire emergent coset block. The argument i is the
OUTPUT address; the old value is retrieved at its inverse address. -/
def affineFold (χ : H →* Multiplicative A) (g : G)
    (f : (G ⧸ H) → A) (i : G ⧸ H) : A :=
  f (g⁻¹ • i) + charge H χ g (g⁻¹ • i)

theorem affineFold_at_destination (χ : H →* Multiplicative A)
    (g : G) (f : (G ⧸ H) → A) (i : G ⧸ H) :
    affineFold H χ g f (g • i) = f i + charge H χ g i := by
  simp [affineFold, inv_smul_smul]

theorem affineFold_one (χ : H →* Multiplicative A) (f : (G ⧸ H) → A) :
    affineFold H χ 1 f = f := by
  funext i
  have hc : stabilizerCarry H 1 i = 1 := by
    apply Subtype.ext
    simp [stabilizerCarry, carry]
  simp [affineFold, charge, hc]

theorem affineFold_mul (χ : H →* Multiplicative A) (g h : G)
    (f : (G ⧸ H) → A) :
    affineFold H χ (g*h) f = affineFold H χ g (affineFold H χ h f) := by
  funext i
  simp only [affineFold, mul_inv_rev, mul_smul, charge_mul, smul_inv_smul]
  abel

/-- A nonzero charge at any stationary address disallows a fixed
state of the ENTIRE affine world, regardless of all other slots. -/
theorem affineFold_no_fixed_of_address
    (χ : H →* Multiplicative A) (g : G) (i : G ⧸ H)
    (hi : g • i = i) (hne : charge H χ g i ≠ 0)
    (f : (G ⧸ H) → A) : affineFold H χ g f ≠ f := by
  intro hf
  have hv := affineFold_at_destination H χ g f i
  rw [hf, hi] at hv
  exact hne (add_left_cancel (a := f i) (by simpa using hv.symm))

theorem coset_unit_fixed_of_mem {g : G} (hg : g ∈ H) :
    g • (QuotientGroup.mk (1:G) : G ⧸ H) = QuotientGroup.mk (1:G) := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
  simpa using H.inv_mem hg

/-- A nonidentity member of the stabilizer gives a nonzero
root-address charge whenever its native torsion character is injective. -/
theorem charge_nonzero_at_fixed
    (χ : H →* Multiplicative A) (hχ : Function.Injective χ)
    {g : G} (hg : g ≠ 1) (i : G ⧸ H) (hi : g • i=i) :
    charge H χ g i ≠ 0 := by
  intro hz
  have hχz : χ (stabilizerCarry H g i)=1 := by
    exact hz
  have hsc := hχ (hχz.trans (map_one χ).symm)
  have he : carry H g i=1 := congrArg Subtype.val hsc
  unfold carry at he
  rw [hi] at he
  apply hg
  have h' := congrArg (fun x => i.out * x * i.out⁻¹) he
  simpa [mul_assoc] using h'

/-- Directly construct an affine action on the product of all
cyclic-subgroup coset blocks. A single nontrivial g is rejected by
its OWN block, even when the group is nonabelian. -/
abbrev DeckState := (j : G) → (G ⧸ Subgroup.zpowers j) → A

def deckFold (χ : (j : G) → Subgroup.zpowers j →* Multiplicative A)
    (g : G) (f : DeckState (G:=G) (A:=A)) : DeckState (G:=G) (A:=A) :=
  fun j => affineFold (Subgroup.zpowers j) (χ j) g (f j)

theorem deckFold_one (χ : (j : G) → Subgroup.zpowers j →* Multiplicative A)
    (f : DeckState (G:=G) (A:=A)) : deckFold χ 1 f=f := by
  funext j
  exact affineFold_one _ _ _

theorem deckFold_mul (χ : (j : G) → Subgroup.zpowers j →* Multiplicative A)
    (g h : G) (f : DeckState (G:=G) (A:=A)) :
    deckFold χ (g*h) f=deckFold χ g (deckFold χ h f) := by
  funext j
  exact affineFold_mul _ _ _ _ _

theorem deckFold_free (χ : (j : G) → Subgroup.zpowers j →* Multiplicative A)
    (hχ : ∀ j, Function.Injective (χ j)) {g : G} (hg : g≠1)
    (f : DeckState (G:=G) (A:=A)) : deckFold χ g f≠f := by
  let H := Subgroup.zpowers g
  let i : G ⧸ H := QuotientGroup.mk (1:G)
  have hm : g ∈ H := Subgroup.mem_zpowers g
  have hi : g • i=i := coset_unit_fixed_of_mem H hm
  have hne : charge H (χ g) g i ≠ 0 :=
    charge_nonzero_at_fixed H (χ g) (hχ g) hg i hi
  intro hf
  have he := congrFun hf g
  exact affineFold_no_fixed_of_address H (χ g) g i hi hne (f g) he

/-- Construct the stabilizer character from the actual torsion
point of the SAME order. The only geometric input is the point supply,
not a Chow source for any requested Hodge direction. -/
theorem cyclic_character_of_torsion (g : G) (tau : A)
    (ht : addOrderOf tau=orderOf g) :
    ∃ χ : Subgroup.zpowers g →* Multiplicative A, Function.Injective χ := by
  let a : Multiplicative A := Multiplicative.ofAdd tau
  have he : Nat.card (Subgroup.zpowers g)=Nat.card (Subgroup.zpowers a) := by
    rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf]
    exact ht.symm
  let e := mulEquivOfCyclicCardEq he
  refine ⟨(Subgroup.zpowers a).subtype.comp e.toMonoidHom, ?_⟩
  exact Subtype.val_injective.comp e.injective

/-- Every finite group can be assigned a free affine world action using
one cyclic block per group address, whenever the point group has the
owner's exact-order marks. No commutativity of the deck group is used. -/
theorem exists_free_deckFold [Finite G]
    (hmarks : ∀ n : ℕ, 0<n → ∃ tau : A, addOrderOf tau=n) :
    ∃ χ : (j : G) → Subgroup.zpowers j →* Multiplicative A,
      (∀ f, deckFold χ 1 f=f) ∧
      (∀ g h f, deckFold χ (g*h) f=deckFold χ g (deckFold χ h f)) ∧
      (∀ g : G, g≠1 → ∀ f, deckFold χ g f≠f) := by
  classical
  have hx : ∀ j : G, ∃ χ : Subgroup.zpowers j →* Multiplicative A,
      Function.Injective χ := by
    intro j
    obtain ⟨tau,ht⟩ := hmarks (orderOf j) (orderOf_pos j)
    exact cyclic_character_of_torsion j tau ht
  choose χ hχ using hx
  exact ⟨χ, deckFold_one χ, deckFold_mul χ,
    fun g hg f => deckFold_free χ hχ hg f⟩

end CosetWaves

section TaggedReturn
variable {G A B M C Z D : Type*} [Group G] [Fintype G] [DecidableEq G]
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup C] [Module ℚ C]
  [AddCommGroup Z] [Module ℚ Z] [AddCommGroup D] [Module ℚ D]

/-- Distinct native addresses retain the entire source under navigation,
rather than averaging its untagged orbit into zero. -/
def taggedWave (act : G →* Module.End ℚ B) (tag : G → B →ₗ[ℚ] C) : B →ₗ[ℚ] C :=
  ∑ g, (tag g).comp (act g)

/-- The actual tagged wave is invariant under the simultaneous left
navigation of the source state and its address label. -/
theorem taggedWave_invariant
    (act : G →* Module.End ℚ B) (actC : G →* Module.End ℚ C)
    (tag : G → B →ₗ[ℚ] C)
    (h : ∀ g j x, actC g (tag j x)=tag (g*j) (act g x))
    (x : B) (g : G) : actC g (taggedWave act tag x)=taggedWave act tag x := by
  classical
  simp only [taggedWave, LinearMap.sum_apply, map_sum, LinearMap.comp_apply, h]
  calc
    _ = ∑ j : G, tag (g*j) (act (g*j) x) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [map_mul, Module.End.mul_apply]
    _ = _ := Equiv.sum_comp (Equiv.mulLeft g) (fun j => tag j (act j x))

/-- The original chart is recovered exactly by the root-address probe;
the finite number of other transported states is immaterial. -/
theorem taggedWave_decode
    (act : G →* Module.End ℚ B) (tag : G → B →ₗ[ℚ] C)
    (read : C →ₗ[ℚ] B)
    (h : ∀ j x, read (tag j x)=if j=1 then x else 0)
    (x : B) : read (taggedWave act tag x)=x := by
  classical
  simp [taggedWave, LinearMap.sum_apply, map_sum, h]

/-- Actual native lifting of every address commutes with the genuine
class map; the source is not manufactured from an abstract Betti vector. -/
theorem taggedWave_natural
    (clA : A →ₗ[ℚ] B) (clM : M →ₗ[ℚ] C)
    (actA : G →* Module.End ℚ A) (actB : G →* Module.End ℚ B)
    (tagA : G → A →ₗ[ℚ] M) (tagB : G → B →ₗ[ℚ] C)
    (hact : ∀ g a, clA (actA g a)=actB g (clA a))
    (htag : ∀ g a, clM (tagA g a)=tagB g (clA a))
    (a : A) : clM (taggedWave actA tagA a)=taggedWave actB tagB (clA a) := by
  classical
  simp [taggedWave, LinearMap.sum_apply, map_sum, hact, htag]

/-- Exact original-chart source equivalence under a tagged invariant
quotient return. The forward construction pushes a genuinely native
tagged wave; the reverse construction decodes via the genuine native
pull and root probe. Neither implication chooses a missing Hodge class
as a native cycle. -/
theorem tagged_quotient_source_iff
    (clA : A →ₗ[ℚ] B) (clM : M →ₗ[ℚ] C) (clZ : Z →ₗ[ℚ] D)
    (actA : G →* Module.End ℚ A) (actB : G →* Module.End ℚ B)
    (actC : G →* Module.End ℚ C)
    (tagA : G → A →ₗ[ℚ] M) (tagB : G → B →ₗ[ℚ] C)
    (readA : M →ₗ[ℚ] A) (readB : C →ₗ[ℚ] B)
    (pushN : M →ₗ[ℚ] Z) (pullN : Z →ₗ[ℚ] M)
    (pushB : C →ₗ[ℚ] D) (pullB : D →ₗ[ℚ] C)
    (hact : ∀ g a, clA (actA g a)=actB g (clA a))
    (htag : ∀ g a, clM (tagA g a)=tagB g (clA a))
    (hcompat : ∀ g j x, actC g (tagB j x)=tagB (g*j) (actB g x))
    (hdecode : ∀ j x, readB (tagB j x)=if j=1 then x else 0)
    (hread : ∀ m, clA (readA m)=readB (clM m))
    (hpush : ∀ m, clZ (pushN m)=pushB (clM m))
    (hpull : ∀ z, clM (pullN z)=pullB (clZ z))
    (hnorm : ∀ c, pullB (pushB c)=∑ g, actC g c)
    (x : B) :
    (∃ a, clA a=x) ↔
      ∃ z, clZ z=(Fintype.card G : ℚ)⁻¹ • pushB (taggedWave actB tagB x) := by
  classical
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨(Fintype.card G : ℚ)⁻¹ • pushN (taggedWave actA tagA a), ?_⟩
    rw [map_smul, hpush, taggedWave_natural clA clM actA actB tagA tagB hact htag]
  · rintro ⟨z,hz⟩
    refine ⟨readA (pullN z), ?_⟩
    rw [hread, hpull, hz, map_smul, hnorm]
    have hf := taggedWave_invariant actB actC tagB hcompat x
    simp only [hf, Finset.sum_const, Finset.card_univ]
    have hn : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hn, one_smul]
    exact taggedWave_decode actB tagB readB hdecode x

end TaggedReturn

#print axioms carry_mul
#print axioms deckFold_free
#print axioms taggedWave_invariant
#print axioms taggedWave_decode
#print axioms tagged_quotient_source_iff

section ResidueTags
open Classical
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Equal-total exponent words cannot fit below one another unless
they have the same entire cardinal address. This is the exact
no-collision condition of the D-fold dual monomial. -/
theorem equal_of_exponent_budget (a b : I → ℕ)
    (ht : ∑ i, a i=∑ i, b i) (hle : ∀ i, a i≤b i) : a=b := by
  funext i
  by_contra! h
  have hlt : a i<b i := lt_of_le_of_ne (hle i) h
  have hs : (∑ j, a j)<∑ j, b j :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i,Finset.mem_univ i,hlt⟩
  exact (ne_of_lt hs) ht

/-- The finite projective slot capacity check: a fixed-total tagged
monomial paired with a complementary monomial reads exactly the delta.
The actual projective intersection interpretation is separate. -/
def tagRead (a b : I → ℕ) : ℚ := by
  classical
  exact if ∀ i, a i≤b i then 1 else 0

theorem tagRead_eq_delta (a b : I → ℕ)
    (ht : ∑ i, a i=∑ i, b i) :
    tagRead a b=if a=b then 1 else 0 := by
  classical
  by_cases h : a=b
  · subst b
    simp [tagRead]
  · have hn : ¬ ∀ i, a i≤b i := fun hle => h (equal_of_exponent_budget a b ht hle)
    simp [tagRead,h,hn]

/-- Permutation of a list of injective multi-digit address words
gives pairwise orthogonal readouts, including noncommuting permutations. -/
def permTag (code : I → J → ℕ) (σ : Equiv.Perm I) : I × J → ℕ :=
  fun ij => code (σ.symm ij.1) ij.2

theorem permTag_total (code : I → J → ℕ) (σ : Equiv.Perm I) :
    ∑ ij, permTag code σ ij=∑ ij : I × J, code ij.1 ij.2 := by
  classical
  exact Equiv.sum_comp (Equiv.prodCongr σ.symm (Equiv.refl J))
    (fun ij : I × J => code ij.1 ij.2)

theorem permTag_injective (code : I → J → ℕ) (hc : Function.Injective code) :
    Function.Injective (permTag code) := by
  intro σ τ h
  have hs : σ.symm = τ.symm := by
    ext i
    apply hc
    funext j
    exact congrFun h (i,j)
  simpa using congrArg Equiv.symm hs

theorem permTag_orthogonal (code : I → J → ℕ) (hc : Function.Injective code)
    (σ τ : Equiv.Perm I) :
    tagRead (permTag code σ) (permTag code τ)=if σ=τ then 1 else 0 := by
  classical
  have htot := (permTag_total code σ).trans (permTag_total code τ).symm
  rw [tagRead_eq_delta _ _ htot]
  simp [Function.Injective.eq_iff (permTag_injective code hc)]

/-- No mixed-dimensional slot can have more than 2^d coordinate
states per d emergent projective dimensions. -/
theorem succ_le_pow_two (d : ℕ) : d+1≤2^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    omega

theorem mixed_capacity_bound (dims : List ℕ) :
    (dims.map (fun d => d+1)).prod ≤ 2^dims.sum := by
  induction dims with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,pow_add]
    exact Nat.mul_le_mul (succ_le_pow_two d) ih

end ResidueTags

section GhostAverage
variable {G B : Type*} [Group G] [Fintype G] [AddCommGroup B] [Module ℚ B]
open GSTOwnerAffineQuotientWave

/-- An actual source subspace is retained by averaging genuine motions. -/
theorem average_mem_native (act : G →* Module.End ℚ B)
    (S : Submodule ℚ B) (hs : ∀ g x, x∈S → act g x∈S)
    (x : B) (hx : x∈S) : waveAverage act x∈S := by
  classical
  unfold waveAverage
  simp only [LinearMap.smul_apply,LinearMap.sum_apply]
  exact S.smul_mem _ (S.sum_mem (fun g _ => hs g x hx))

/-- An invariant residual class MODULO the native image has an actual
invariant representative in the ambient rational Hodge space. This is
the exact fixed-defect lift through a finite quotient, with no use of
a presumed Chow representative of the residual. -/
theorem fixed_defect_lifts_to_fixed
    (act : G →* Module.End ℚ B) (S : Submodule ℚ B)
    (x : B) (hx : ∀ g, act g x-x∈S) :
    ∃ y, (∀ g, act g y=y) ∧ y-x∈S := by
  classical
  refine ⟨waveAverage act x, fun g => waveAverage_invariant act x g, ?_⟩
  have hs : (Fintype.card G : ℚ)⁻¹ • (∑ g : G, (act g x-x)) ∈ S :=
    S.smul_mem _ (S.sum_mem (fun g _ => hx g))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,smul_sub] at hs
  have hn : (Fintype.card G : ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt Fintype.card_pos)
  rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul,inv_mul_cancel₀ hn,one_smul] at hs
  simpa only [waveAverage,LinearMap.smul_apply,LinearMap.sum_apply] using hs

/-- The native-source condition on every invariant ambient channel
is equivalent to the absence of any nonzero invariant residual
modulo the actual native image, not to the absence of ALL residuals. -/
theorem invariant_native_iff_fixed_defect_zero
    (act : G →* Module.End ℚ B) (S : Submodule ℚ B) :
    (∀ x : B, (∀ g, act g x=x) → x∈S) ↔
      (∀ x : B, (∀ g, act g x-x∈S) → x∈S) := by
  constructor
  · intro h x hx
    obtain ⟨y,hy,hsub⟩ := fixed_defect_lifts_to_fixed act S x hx
    have hm := S.sub_mem (h y hy) hsub
    simpa using hm
  · intro h x hx
    apply h x
    intro g
    rw [hx,sub_self]
    exact S.zero_mem

end GhostAverage

#print axioms exists_free_deckFold
#print axioms permTag_orthogonal
#print axioms mixed_capacity_bound
#print axioms invariant_native_iff_fixed_defect_zero

end GSTOwnerNonabelianReserve
