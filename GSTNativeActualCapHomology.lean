import GSTNativeActualCapCycleMap
import GSTNativeActualCapCochainDescent

/-! The true cap map descends to actual singular homology. Both
arguments are now defined on the actual quotient, not on formal
coordinates or an assumed pairing. No Poincare duality/source
surjectivity is asserted. -/
noncomputable section
namespace GSTNativeActualCapHomology
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeFiniteChainCalibration GSTNativeActualCapPort
open GSTNativeActualCapDifferential GSTNativeActualCapCycleMap GSTNativeActualCapCochainDescent

abbrev chainSC (X:TopCat) (n:ℕ) := (singularChainsOf X).sc n

/-- The primitive quotient of actual cycles by actual incoming boundary
cycles, using the same ModuleCat homology presentation as the native
cohomology construction. -/
def boundCycles (X:TopCat) (n:ℕ) : Submodule ℚ (cycles X n) :=
  LinearMap.range (chainSC X n).moduleCatToCycles

abbrev actualHomology (X:TopCat) (n:ℕ) := (cycles X n) ⧸ boundCycles X n

def actualHomologyIso (X:TopCat) (n:ℕ) :
    actualHomology X n ≃ₗ[ℚ] (singularChainsOf X).homology n :=
  (chainSC X n).moduleCatHomologyIso.toLinearEquiv.symm

theorem boundCycles_iff (X:TopCat) (n:ℕ) (z:cycles X n) :
    z∈boundCycles X n ↔ z.val∈LinearMap.range ((singularChainsOf X).d (n+1) n).hom := by
  have hnext : (ComplexShape.down ℕ).prev n=n+1 := by simp
  constructor
  · rintro ⟨b,hb⟩
    have hh : (singularChainsOf X).d ((ComplexShape.down ℕ).prev n) n b=z.val :=
      congrArg Subtype.val hb
    have hex : ∃ c:(singularChainsOf X).X ((ComplexShape.down ℕ).prev n),
        (singularChainsOf X).d ((ComplexShape.down ℕ).prev n) n c=z.val := ⟨b,hh⟩
    rw [hnext] at hex
    exact hex
  · intro h
    have hex : ∃ c:(singularChainsOf X).X ((ComplexShape.down ℕ).prev n),
        (singularChainsOf X).d ((ComplexShape.down ℕ).prev n) n c=z.val := by
      rw [hnext]
      exact h
    obtain ⟨b,hb⟩ := hex
    exact ⟨b,Subtype.ext hb⟩

theorem capGen_cycle (X:TopCat) (k r:ℕ) (β:cocycles X r) (z:cycles X (k+r)) :
    capGen X (k+r) k r le_rfl (cochainRead X r β) z.val ∈ cycles X k := by
  cases k with
  | zero =>
      change (singularChainsOf X).d 0 ((ComplexShape.up ℕ).prev 0) _=0
      rw [CochainComplex.prev_nat_zero]
      have h : (singularChainsOf X).d 0 0=0 := (singularChainsOf X).shape 0 0 (by decide)
      rw [h]
      rfl
  | succ k =>
      -- Relabel source degree by arithmetic equality without changing the chain.
      have h : k+1+r=k+r+1 := by omega
      let z' : cycles X (k+r+1) := h ▸ z
      have he := actual_cap_cycle_pos X k r β z'
      -- Generalized capGen has fixed physical prefix and suffix, independent of
      -- the proof of the source-degree equality.
      have aux : ∀ (m:ℕ) (hm:m=k+r+1) (c:cycles X m),
          capGen X m (k+1) r (by omega) (cochainRead X r β) c.val ∈ cycles X (k+1) := by
        intro m hm c
        subst m
        exact actual_cap_cycle_pos X k r β c
      exact aux (k+1+r) h z

def capCycles (X:TopCat) (k r:ℕ) (β:cocycles X r) :
    cycles X (k+r) →ₗ[ℚ] cycles X k where
  toFun z:=⟨capGen X (k+r) k r le_rfl (cochainRead X r β) z.val, capGen_cycle X k r β z⟩
  map_add' x y := by apply Subtype.ext; exact map_add _ _ _
  map_smul' q x := by apply Subtype.ext; exact map_smul _ _ _

theorem capCycles_bound (X:TopCat) (k r:ℕ) (β:cocycles X r) :
    boundCycles X (k+r) ≤ (boundCycles X k).comap (capCycles X k r β) := by
  intro z hz
  obtain ⟨w,hw⟩ := (boundCycles_iff X (k+r) z).mp hz
  apply (boundCycles_iff X k (capCycles X k r β z)).mpr
  change capGen X (k+r) k r le_rfl (cochainRead X r β) z.val∈
    LinearMap.range ((singularChainsOf X).d (k+1) k).hom
  rw [← hw,actual_cap_boundary]
  exact LinearMap.mem_range_self _ _

def capHomology (X:TopCat) (k r:ℕ) (β:cocycles X r) :
    actualHomology X (k+r) →ₗ[ℚ] actualHomology X k :=
  (boundCycles X (k+r)).liftQ ((boundCycles X k).mkQ.comp (capCycles X k r β))
    (fun z hz => (Submodule.Quotient.mk_eq_zero _).mpr (capCycles_bound X k r β hz))

theorem capHomology_mk (X:TopCat) (k r:ℕ) (β:cocycles X r) (z:cycles X (k+r)) :
    capHomology X k r β ((boundCycles X (k+r)).mkQ z) =
      (boundCycles X k).mkQ (capCycles X k r β z) := rfl

#print axioms actualHomologyIso
#print axioms boundCycles_iff
#print axioms capGen_cycle
#print axioms capHomology
end GSTNativeActualCapHomology
