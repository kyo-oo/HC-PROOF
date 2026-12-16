import GSTUniversalChowSourceSaturation
import waves.GSTNCohomologyV3
import Mathlib

/-!
# Owner-native GST graph matching waves and D-fold return

This is an extension of the two-slot Koszul source law in
`GSTUniversalResolvedSupportHodge`, the U/J/M signed-fold cancellation in
`GSTGraphV2HandwrittenAnchoredCocycle`, and the all-weight graph source
architecture in `GSTPermanentGeometryReserve`.

These are exact finite algebraic identities, not an assertion of universal
Hodge-source surjectivity. The full matching/clone rank argument and the
geometric scope are in research/proof-assembly/owner-matching-wave/proof.md.
-/

namespace GSTOwnerMatchingWaveBirth

section Ring
variable {R : Type*} [CommRing R]

/-- Every matching contributes one signed native packet. -/
def matchingWave (pairs : List (R × R)) : R :=
  (pairs.map fun t => t.1 - t.2).prod

/-- The total active paired-slot charge. -/
def pairedCharge (pairs : List (R × R)) : R :=
  (pairs.map fun t => t.1 + t.2).sum

/-- GST local wave cancellation propagates over every finite matching. -/
theorem pairedCharge_mul_matchingWave (pairs : List (R × R))
    (h : ∀ t ∈ pairs, t.1 ^ 2 = 0 ∧ t.2 ^ 2 = 0) :
    pairedCharge pairs * matchingWave pairs = 0 := by
  induction pairs with
  | nil => simp [pairedCharge, matchingWave]
  | cons t ts ih =>
    have ht := h t (by simp)
    have hs := ih (fun p hp => h p (by simp [hp]))
    have hlocal : (t.1+t.2)*(t.1-t.2)=0 := by
      calc
        _ = t.1^2-t.2^2 := by ring
        _ = 0 := by rw [ht.1, ht.2]; ring
    simp only [pairedCharge, matchingWave, List.map_cons, List.sum_cons, List.prod_cons] at *
    calc
      _ = ((t.1+t.2)*(t.1-t.2)) * (List.map (fun t : R × R => t.1-t.2) ts).prod +
          (t.1-t.2)*((List.map (fun t : R × R => t.1+t.2) ts).sum *
          (List.map (fun t : R × R => t.1-t.2) ts).prod) := by ring
      _ = 0 := by rw [hlocal, hs]; simp

/-- The unmatched part of a D-fold is the only part capable of raising a wave. -/
theorem frozenCharge_power (A B Z : R) (h : A*Z=0) (n : ℕ) :
    (A+B)^n*Z = B^n*Z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_assoc, ih]
    calc
      (A+B)*(B^n*Z) = B^n*(A*Z)+B*(B^n*Z) := by ring
      _ = B*(B^n*Z) := by rw [h]; ring
      _ = B*B^n*Z := by ring

/-- A square-zero local slot consumes exactly one unmatched dimension. -/
theorem add_squareZero_nilpotent (a b : R) (n : ℕ)
    (ha : a^2=0) (hb : b^n=0) : (a+b)^(n+1)=0 := by
  have haux : ∀ k : ℕ, (a+b)^(k+1) = b^(k+1)+(k+1 : R)*a*b^k := by
    intro k
    induction k with
    | zero => simp; ring
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      push_cast
      calc
        _ = b^(k+1)*b + ((k+1 : R)+1)*a*b^(k+1) + (k+1 : R)*a^2*b^k := by
          rw [pow_succ b k]; ring
        _ = _ := by rw [ha]; ring
  rw [haux, hb, pow_succ, hb]
  simp

/-- All vacuum slots together have one more nilpotence degree than their count. -/
theorem vacuumCharge_nilpotent (vacuum : List R)
    (h : ∀ a ∈ vacuum, a^2=0) : vacuum.sum^(vacuum.length+1)=0 := by
  induction vacuum with
  | nil => simp
  | cons a ts ih =>
    have ha := h a (by simp)
    have ht := ih (fun t ht => h t (by simp [ht]))
    simpa only [List.sum_cons, List.length_cons] using
      add_squareZero_nilpotent a ts.sum (ts.length+1) ha ht

/-- All-weight source primitive: paired waves stop after the precise number
of unmatched slots, including a graph with arbitrarily many vacuum slots. -/
theorem matchingWave_allWeight_primitive (pairs : List (R × R))
    (vacuum : List R)
    (hp : ∀ t ∈ pairs, t.1^2=0 ∧ t.2^2=0)
    (hv : ∀ a ∈ vacuum, a^2=0) :
    (pairedCharge pairs+vacuum.sum)^(vacuum.length+1) * matchingWave pairs = 0 := by
  rw [frozenCharge_power _ _ _ (pairedCharge_mul_matchingWave pairs hp),
      vacuumCharge_nilpotent vacuum hv, zero_mul]
/-- Actual graph/frozen primitive source channels coexist with vacuum slots:
no need to pair the surviving slots within the original graph blocks.
This is the mixed-source extension of the owner's P/D tensor birth. -/
theorem frozenSource_matchingWave_primitive (pairs : List (R × R))
    (vacuum : List R) (A G : R) (hG : A*G=0)
    (hp : ∀ t ∈ pairs, t.1^2=0 ∧ t.2^2=0)
    (hv : ∀ a ∈ vacuum, a^2=0) :
    (A+(pairedCharge pairs+vacuum.sum))^(vacuum.length+1)*
      (G*matchingWave pairs)=0 := by
  rw [← mul_assoc, frozenCharge_power _ _ _ hG]
  calc
    _ = G*((pairedCharge pairs+vacuum.sum)^(vacuum.length+1)*matchingWave pairs) := by ring
    _ = 0 := by rw [matchingWave_allWeight_primitive pairs vacuum hp hv]; ring
end Ring

section Recursion
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- U/D graph ladder. The signed imbalance is consumed exactly by raising. -/
theorem ladder_lowering (U D : V →ₗ[ℚ] V) (w : ℕ → V) (N : ℚ)
    (hw : ∀ r, w (r+1)=U (w r)) (hzero : D (w 0)=0)
    (hc : ∀ r, D (w (r+1))=U (D (w r))+(N-2*(r:ℚ)) • w r) :
    ∀ r, D (w (r+1))=(((r:ℚ)+1)*(N-(r:ℚ))) • w r := by
  intro r
  induction r with
  | zero => simp [hc 0, hzero]
  | succ r ih =>
    rw [hc, ih, map_smul, ← hw r, ← add_smul]
    push_cast
    ring_nf

/-- One local swap path contributes a signed integer coefficient in both
neighboring channels; equality of the two weights cancels the flux. -/
theorem signed_neighbor_cancel (a b c d : ℚ) (h : a*c=b*d) :
    a*c + (-b)*d=0 := by linarith

end Recursion

/-- Divide only by the multiplicities of independent dimensionless slots. -/
def cloneWeight (d : ℕ) : ℕ → ℚ
  | 0 => 1
  | r+1 => cloneWeight d r / ((d:ℚ)-(r:ℚ))

/-- Exact return conservation: there are d-r choices of unused slots, and
all return to the same genuine projective monomial. -/
theorem cloneWeight_return (d r : ℕ) (h : r<d) :
    ((d:ℚ)-(r:ℚ))*cloneWeight d (r+1)=cloneWeight d r := by
  rw [cloneWeight]
  have hne : (d:ℚ)-(r:ℚ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt h))
  field_simp

/-- The all-weight clone return never loses a native scalar below saturation. -/
theorem cloneWeight_ne_zero (d r : ℕ) (h : r≤d) : cloneWeight d r ≠ 0 := by
  induction r with
  | zero => simp [cloneWeight]
  | succ r ih =>
    rw [cloneWeight]
    apply div_ne_zero (ih (by omega))
    exact sub_ne_zero.mpr (by exact_mod_cast (show d ≠ r by omega))

section NativeFold
open GSTUniversalChowSourceSaturation
variable {I A B : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]

/-- Distinct geometric readouts avoid the common-readout rank-two bottleneck.
The source list is the returned matching wave frame, with complementary
monomial readouts constructed in the accompanying proof. -/
noncomputable def matchingFold (ell : I → A →ₗ[ℚ] ℚ)
    (z : I → A) (next : I → I) : Module.End ℚ A :=
  ∑ i, sourceAction (ell i) (z (next i))

theorem matchingFold_on_channel (ell : I → A →ₗ[ℚ] ℚ)
    (z : I → A) (next : I → I)
    (hd : ∀ i j, ell i (z j) = if i=j then 1 else 0) (j : I) :
    matchingFold ell z next (z j) = z (next j) := by
  classical
  simp [matchingFold, LinearMap.sum_apply, sourceAction, hd]

/-- Single fixed fold, no choice of new operator per iteration. -/
noncomputable def matchingOrbit (ell : I → A →ₗ[ℚ] ℚ)
    (z : I → A) (next : I → I) (first : I) : ℕ → A
  | 0 => z first
  | n+1 => matchingFold ell z next (matchingOrbit ell z next first n)

theorem matchingOrbit_exact (ell : I → A →ₗ[ℚ] ℚ)
    (z : I → A) (next : I → I)
    (hd : ∀ i j, ell i (z j) = if i=j then 1 else 0) (first : I) :
    ∀ n, matchingOrbit ell z next first n = z (next^[n] first) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [matchingOrbit, ih, matchingFold_on_channel ell z next hd,
      Function.iterate_succ_apply']

/-- Owner native-to-Betti square for a *single* distinct-readout fold. -/
theorem matchingFold_commutes (cl : A →ₗ[ℚ] B)
    (ell : I → A →ₗ[ℚ] ℚ) (rho : I → B →ₗ[ℚ] ℚ)
    (z : I → A) (next : I → I)
    (hread : ∀ i a, ell i a = rho i (cl a)) (a : A) :
    cl (matchingFold ell z next a) = matchingFold rho (fun i => cl (z i)) next (cl a) := by
  classical
  simp [matchingFold, LinearMap.sum_apply, sourceAction, map_sum, map_smul, hread]

/-- A traversed frame yields the whole source span from one native fold and
one native seed. No claim that an arbitrary destination Hodge sector is this span. -/
theorem matchingOrbit_span_eq_frame (cl : A →ₗ[ℚ] B)
    (ell : I → A →ₗ[ℚ] ℚ) (z : I → A) (next : I → I)
    (hd : ∀ i j, ell i (z j) = if i=j then 1 else 0) (first : I)
    (hvisit : ∀ i, ∃ n : ℕ, next^[n] first=i) :
    Submodule.span ℚ (Set.range (fun n => cl (matchingOrbit ell z next first n))) =
      Submodule.span ℚ (Set.range (fun i => cl (z i))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨n, rfl⟩
    change cl (matchingOrbit ell z next first n) ∈ _
    rw [matchingOrbit_exact ell z next hd]
    exact Submodule.subset_span (Set.mem_range_self (next^[n] first))
  · apply Submodule.span_le.mpr
    rintro y ⟨i, rfl⟩
    obtain ⟨n, hn⟩ := hvisit i
    apply Submodule.subset_span
    refine ⟨n, ?_⟩
    change cl (matchingOrbit ell z next first n) = cl (z i)
    rw [matchingOrbit_exact ell z next hd, hn]
end NativeFold

section NCohomology
open GSTNCohomology GSTNCohomologyV3
variable {A : Type*} [AddCommGroup A] [Module ℚ A]

/-- Actual N-hole shape of the returned independent native graph channels. -/
def returnedHoleShape (r : ℕ) : NShape where
  holes := r
  channel := Fin.val
  distinct := by
    intro i j hne heq
    exact hne (Fin.ext heq)

/-- Read out the true independently constructed complementary intersections. -/
def nativeHoleReadout (r : ℕ) (ell : Fin r → A →ₗ[ℚ] ℚ)
    (a : A) : HoleCoordinates (returnedHoleShape r) := fun i => ell i a

/-- Native packet basis really realizes the OWNER'S independent N-hole
basis, if its complementary intersection detectors are the actual delta
matrix constructed by the pivot-monomial procedure. -/
theorem nativeHoleReadout_basis (r : ℕ) (ell : Fin r → A →ₗ[ℚ] ℚ)
    (z : Fin r → A) (hd : ∀ i j, ell i (z j)=if j=i then 1 else 0)
    (j : Fin r) : nativeHoleReadout r ell (z j) =
      independentHoleBasis (returnedHoleShape r) j := by
  funext i
  simp only [nativeHoleReadout, independentHoleBasis]
  split
  · rename_i h
    have hh : j = (i : Fin r) := h
    rw [hh]
    exact (hd (i : Fin r) (i : Fin r)).trans (if_pos rfl)
  · rename_i h
    have hh : j ≠ (i : Fin r) := h
    simpa only [hh, if_false] using hd (i : Fin r) j

/-- The original V3 reconstruction is now directly tied to the native
complementary detector coordinates, not an arbitrary target coordinate map. -/
theorem nativeHoleReadout_reconstruct (r : ℕ) (ell : Fin r → A →ₗ[ℚ] ℚ)
    (a : A) (j : Fin (returnedHoleShape r).holes) :
    (∑ i, nativeHoleReadout r ell a i * independentHoleBasis (returnedHoleShape r) i j) =
      nativeHoleReadout r ell a j :=
  independentHoleBasis_reconstruct _ _ _
end NCohomology

#print axioms frozenSource_matchingWave_primitive
#print axioms nativeHoleReadout_basis
#print axioms nativeHoleReadout_reconstruct
#print axioms matchingOrbit_span_eq_frame
#print axioms matchingFold_commutes
#print axioms matchingWave_allWeight_primitive
#print axioms ladder_lowering
#print axioms cloneWeight_return
#print axioms cloneWeight_ne_zero
end GSTOwnerMatchingWaveBirth

namespace GSTOwnerMatchingWaveBirth
section SlotGraph
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Signed graph U/J waves expressed on all finite N-hole addresses.
Degree is the cardinal of an address, not a fixed ambient dimension. -/
def slotUp (f : Finset I → ℚ) (s : Finset I) : ℚ :=
  ∑ i ∈ s, f (s.erase i)

def slotDown (f : Finset I → ℚ) (s : Finset I) : ℚ :=
  ∑ j ∈ sᶜ, f (insert j s)

/-- Every off-diagonal replacement is exactly the same in both wave orders;
only the diagonal unused/used cardinal charge survives. -/
theorem slotGraph_commutator (f : Finset I → ℚ) (s : Finset I) :
    slotDown (slotUp f) s - slotUp (slotDown f) s =
      ((Fintype.card I : ℚ) - 2*(s.card : ℚ))*f s := by
  classical
  have hdu : slotDown (slotUp f) s =
      ∑ j ∈ sᶜ, (f s + ∑ i ∈ s, f (insert j (s.erase i))) := by
    unfold slotDown slotUp
    apply Finset.sum_congr rfl
    intro j hj
    have hjs : j ∉ s := Finset.mem_compl.mp hj
    rw [Finset.sum_insert hjs, Finset.erase_insert hjs]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hne : j ≠ i := fun h => hjs (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne]
  have hud : slotUp (slotDown f) s =
      ∑ i ∈ s, (f s + ∑ j ∈ sᶜ, f (insert j (s.erase i))) := by
    unfold slotUp slotDown
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.compl_erase, Finset.sum_insert (by simpa using hi), Finset.insert_erase hi]
  rw [hdu, hud, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (s := sᶜ) (t := s),
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_compl]
  push_cast [Finset.card_le_univ]
  ring

#print axioms slotGraph_commutator
end SlotGraph
end GSTOwnerMatchingWaveBirth

namespace GSTOwnerMatchingWaveBirth
section IndependentBlockReturn
variable {I J R : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CommRing R]

/-- Actual occupancy count after each dimensionless graph address is returned
into its emergent block. No geometry assigned to the individual slots. -/
def blockOcc (g : I → J) (s : Finset I) (j : J) : ℕ :=
  (s.filter (fun i => g i=j)).card

def blockSize (g : I → J) (j : J) : ℕ := blockOcc g Finset.univ j

theorem blockOcc_le_size (g : I → J) (s : Finset I) (j : J) :
    blockOcc g s j ≤ blockSize g j := by
  unfold blockOcc blockSize
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩

theorem blockOcc_compl (g : I → J) (s : Finset I) (j : J) :
    blockOcc g sᶜ j = blockSize g j - blockOcc g s j := by
  unfold blockSize blockOcc
  have h : sᶜ.filter (fun i => g i=j) =
      (Finset.univ.filter (fun i => g i=j)) \ (s.filter (fun i => g i=j)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  rw [h, Finset.card_sdiff]
  congr 1
  congr 1
  apply Finset.inter_eq_left.mpr
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩

theorem blockOcc_insert (g : I → J) (s : Finset I) (i : I) (hi : i ∉ s) (j : J) :
    blockOcc g (insert i s) j = if g i=j then blockOcc g s j+1 else blockOcc g s j := by
  unfold blockOcc
  rw [Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp [hi])]
  · rfl

/-- Abstract factorwise return; the next theorem uses the explicit rational
clone weights to supply its local scalar rule. -/
def blockPacket (g : I → J) (F : J → ℕ → R) (s : Finset I) : R :=
  ∏ j, F j (blockOcc g s j)

/-- The actual full D-fold equality. Sum every available one-slot birth;
the result equals multiplication by the complete destination charge.
This requires a scalar conservation law for each one of the existing blocks,
not a preimage of any target packet. -/
theorem blockPacket_raise (g : I → J) (F : J → ℕ → R) (x : J → R)
    (hlocal : ∀ j r, r ≤ blockSize g j →
      ((blockSize g j-r : ℕ) : R) * F j (r+1) = x j * F j r)
    (s : Finset I) :
    (∑ i ∈ sᶜ, blockPacket g F (insert i s)) = (∑ j, x j) * blockPacket g F s := by
  classical
  rw [← Finset.sum_fiberwise sᶜ g (fun i => blockPacket g F (insert i s)), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  let A := fun l => F l (blockOcc g s l)
  let B := F j (blockOcc g s j+1)
  let rest := ∏ l ∈ Finset.univ.erase j, A l
  have hone : ∀ i ∈ sᶜ.filter (fun i => g i=j),
      blockPacket g F (insert i s) = B*rest := by
    intro i hi
    obtain ⟨hic, hij⟩ := Finset.mem_filter.mp hi
    have his := Finset.mem_compl.mp hic
    unfold blockPacket
    calc
      _ = ∏ l, Function.update A j B l := by
        apply Finset.prod_congr rfl
        intro l hl
        rw [blockOcc_insert g s i his, hij]
        by_cases h : j=l
        · subst l; simp [B]
        · simp [h, Ne.symm h, A]
      _ = B*rest := by
        rw [Finset.prod_update_of_mem (Finset.mem_univ j)]
        simp [rest, Finset.sdiff_singleton_eq_erase]
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul]
  change ((blockOcc g sᶜ j : ℕ) : R) * (B*rest) = x j * blockPacket g F s
  rw [blockOcc_compl, ← mul_assoc]
  have h := hlocal j (blockOcc g s j) (blockOcc_le_size g s j)
  change ((blockSize g j-blockOcc g s j : ℕ) : R)*B=x j*A j at h
  rw [h, mul_assoc]
  congr 1
  exact Finset.mul_prod_erase Finset.univ A hj

end IndependentBlockReturn

section RationalCloneReturn
variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The explicit local returned monomial; true divisor powers enter only
through the chart's original nilpotence degree. -/
def cloneMonomial (d : ℕ) (x : R) (r : ℕ) : R :=
  algebraMap ℚ R (cloneWeight d r) * x^r

theorem cloneMonomial_local (d r : ℕ) (x : R)
    (hx : x^(d+1)=0) (hr : r≤d) :
    ((d-r : ℕ) : R)*cloneMonomial d x (r+1)=x*cloneMonomial d x r := by
  by_cases h : r=d
  · subst r
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, cloneMonomial]
    rw [← mul_assoc, mul_comm x, mul_assoc, ← pow_succ', hx, mul_zero]
  · have hlt : r<d := by omega
    have hh := congrArg (algebraMap ℚ R) (cloneWeight_return d r hlt)
    rw [map_mul, map_sub, map_natCast, map_natCast] at hh
    unfold cloneMonomial
    rw [Nat.cast_sub hr, ← mul_assoc, hh, pow_succ]
    ring

/-- Simultaneous concrete clone return for EVERY block partition, including
empty and fully occupied blocks. No target-side existence premise. -/
theorem clonePacket_raise {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (g : I → J) (x : J → R)
    (hx : ∀ j, x j^(blockSize g j+1)=0) (s : Finset I) :
    (∑ i ∈ sᶜ, blockPacket g (fun j r => cloneMonomial (blockSize g j) (x j) r) (insert i s)) =
      (∑ j, x j) * blockPacket g (fun j r => cloneMonomial (blockSize g j) (x j) r) s := by
  exact blockPacket_raise g _ x (fun j r hr => cloneMonomial_local _ r _ (hx j) hr) s

#print axioms clonePacket_raise
end RationalCloneReturn
end GSTOwnerMatchingWaveBirth

namespace GSTOwnerMatchingWaveBirth
/-- The integer multiplicity of each symmetric block expansion is exactly
cancelled by its returned address weight. -/
theorem cloneWeight_descFactorial (d r : ℕ) (hr : r≤d) :
    (d.descFactorial r : ℚ)*cloneWeight d r=1 := by
  induction r with
  | zero => simp [cloneWeight]
  | succ r ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (show r≤d by omega)]
    calc
      _ = (d.descFactorial r : ℚ)*(((d:ℚ)-(r:ℚ))*cloneWeight d (r+1)) := by ring
      _ = 1 := by rw [cloneWeight_return d r (by omega), ih (by omega)]

/-- One block polynomial expansion has r! identical ordered words for each
r-subset, and the D-fold return cancels this entire multiplicity exactly. -/
theorem cloneWeight_symmetricMultiplicity (d r : ℕ) (hr : r≤d) :
    (r.factorial : ℚ)*(d.choose r : ℚ)*cloneWeight d r=1 := by
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact cloneWeight_descFactorial d r hr

#print axioms cloneWeight_symmetricMultiplicity
end GSTOwnerMatchingWaveBirth

namespace GSTOwnerMatchingWaveBirth
section IntegralFrame
variable {I K : Type*} [Fintype I] [LinearOrder I] [Field K]

/-- A unit-leading graph frame cannot lose a channel in ANY field.
Instantiate the indices by admissible matching endpoints and the rows by
their corresponding squarefree monomials. This is the finite triangular
argument; no matrix determinant or external rank theorem is needed. -/
theorem triangularWave_unique (a : I → I → K) (c : I → K)
    (hdiag : ∀ i, a i i ≠ 0)
    (hupper : ∀ i j, i < j → a i j=0)
    (hz : ∀ j, ∑ i, c i*a i j=0) : ∀ i, c i=0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  let s := Finset.univ.filter (fun i => c i ≠ 0)
  have hs : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let m := s.max' hs
  have hm : c m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hsum : (∑ i, c i*a i m) = c m*a m m := by
    apply Finset.sum_eq_single_of_mem m (Finset.mem_univ m)
    intro i hi him
    by_cases hci : c i=0
    · rw [hci, zero_mul]
    · have hmem : i∈s := Finset.mem_filter.mpr ⟨hi,hci⟩
      have hlt : i < m := lt_of_le_of_ne (Finset.le_max' s i hmem) him
      rw [hupper i m hlt, mul_zero]
  have hzm := hz m
  rw [hsum] at hzm
  exact (mul_ne_zero hm (hdiag m)) hzm

private theorem sum_integer_lifts (s : Finset I) (f : I → ℚ)
    (h : ∀ i∈s, ∃ z : ℤ, (z:ℚ)=f i) : ∃ z : ℤ, (z:ℚ)=∑ i∈s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j s hjs ih =>
    obtain ⟨a, ha⟩ := h j (by simp)
    obtain ⟨b, hb⟩ := ih (fun i hi => h i (by simp [hi]))
    exact ⟨a+b, by rw [Int.cast_add, ha, hb, Finset.sum_insert hjs]⟩

/-- No rational coefficient hidden by triangular matching can require a
denominator when its actual pivot coordinates are integral. This is the
integer lattice saturation needed for the owner's prime-residue waves. -/
theorem triangularWave_integral (a : I → I → ℤ) (c : I → ℚ) (b : I → ℤ)
    (hdiag : ∀ i, a i i=1)
    (hupper : ∀ i j, i < j → a i j=0)
    (hb : ∀ j, ∑ i, c i*(a i j : ℚ)=(b j : ℚ)) :
    ∀ i, ∃ z : ℤ, (z:ℚ)=c i := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  let s := Finset.univ.filter (fun i => ¬ ∃ z : ℤ, (z:ℚ)=c i)
  have hs : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩⟩
  let m := s.max' hs
  have hm : ¬ ∃ z : ℤ, (z:ℚ)=c m := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hothers : ∀ i∈Finset.univ.erase m, ∃ z : ℤ, (z:ℚ)=c i*(a i m : ℚ) := by
    intro i hi
    by_cases h : ∃ z : ℤ, (z:ℚ)=c i
    · obtain ⟨z,hz⟩ := h
      exact ⟨z*a i m, by rw [Int.cast_mul,hz]⟩
    · have him : i ≠ m := (Finset.mem_erase.mp hi).1
      have hmem : i∈s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      have hlt : i < m := lt_of_le_of_ne (Finset.le_max' s i hmem) him
      exact ⟨0, by simp [hupper i m hlt]⟩
  obtain ⟨z,hz⟩ := sum_integer_lifts (Finset.univ.erase m) _ hothers
  have h := Finset.sum_erase_add Finset.univ (fun i => c i*(a i m : ℚ)) (Finset.mem_univ m)
  rw [← hz, hdiag, Int.cast_one, mul_one, hb] at h
  apply hm
  refine ⟨b m-z, ?_⟩
  rw [Int.cast_sub]
  linarith

#print axioms triangularWave_unique
#print axioms triangularWave_integral
end IntegralFrame
end GSTOwnerMatchingWaveBirth

namespace GSTOwnerMatchingWaveBirth
section RecursiveSource
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The new GST source-birth recursion. On adding a dimensionless slot,
a primitive splits into an unextended old primitive and an explicit sum of
pairings of the new slot against each of the old vacuum slots. The local
U/D law determines its coefficient with no target source assumed. -/
theorem recursivePrimitive_split (U D : V →ₗ[ℚ] V) (a b : V) (m : ℚ)
    (hm : m ≠ 0) (ha : D a + b=0) (hcomm : D (U b)=m • b) :
    D (a+m⁻¹ • U b)=0 ∧ a=(a+m⁻¹ • U b)-m⁻¹ • U b := by
  constructor
  · rw [map_add, map_smul, hcomm, smul_smul, inv_mul_cancel₀ hm, one_smul, ha]
  · abel

/-- Conversely the recursive extension of an old primitive gives a new one;
its two split coordinates satisfy the exact local source condition. -/
theorem recursivePrimitive_birth (U D : V →ₗ[ℚ] V) (b : V) (m : ℚ)
    (hm : m ≠ 0) (hcomm : D (U b)=m • b) :
    D (-(m⁻¹ • U b))+b=0 := by
  rw [map_neg, map_smul, hcomm, smul_smul, inv_mul_cancel₀ hm, one_smul]
  abel

#print axioms recursivePrimitive_split
#print axioms recursivePrimitive_birth
end RecursiveSource
end GSTOwnerMatchingWaveBirth
