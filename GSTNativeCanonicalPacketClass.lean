import GSTNativeCanonicalDiskClass

noncomputable section
namespace GSTNativeCanonicalPacketClass
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeFiniteChainCalibration GSTNativeRelativeDetectorDecomposition
open GSTNativeCanonicalDiskClass GSTNativeNormalClassUniqueness
open scoped BigOperators

variable (X : TopCat) (n : ℕ) {A I : Type*}

/-- A geometric calibration bank, independent of every detector. The atom
index A is to be instantiated with genuine codimension points. -/
structure DiskBank where
  support : A → Set X
  disk : A → I → (singularChainsOf X).X n
  weight : A → I → ℚ
  relations : ∀ x (a : I →₀ ℚ),
    Finsupp.linearCombination ℚ (disk x) a ∈
      LinearMap.range (complementChain X (support x) n).hom ⊔
      LinearMap.range ((singularChainsOf X).d (n+1) n).hom →
      Finsupp.linearCombination ℚ (weight x) a = 0
  decomposition : ∀ x (z : cycles X n),
    ∃ S : Finset I, ∃ w : I → ℚ,
    ∃ η : (singularChainsOf (TopCat.of ↥(support x)ᶜ)).X n,
    ∃ b : (singularChainsOf X).X (n+1),
      z.val = (∑ i ∈ S, w i • disk x i) +
        complementChain X (support x) n η + (singularChainsOf X).d (n+1) n b

def atomWitness (B : DiskBank X n (A:=A) (I:=I)) (x:A) : cocycles X n :=
  Classical.choose (canonical_disk_class X (B.support x) n (B.disk x) (B.weight x)
    (B.relations x) (B.decomposition x))

def atomClass (B : DiskBank X n (A:=A) (I:=I)) (x:A) : singularCohomologyOf X n :=
  classOfCocycle X n (atomWitness X n B x)

theorem atomClass_unique (B : DiskBank X n (A:=A) (I:=I)) (x:A)
    (ψ : cocycles X n)
    (hs : ∀ a, ψ.val.hom (complementChain X (B.support x) n a) = 0)
    (hw : ∀ i, ψ.val.hom (B.disk x i) = B.weight x i) :
    atomClass X n B x = classOfCocycle X n ψ := by
  exact (Classical.choose_spec (canonical_disk_class X (B.support x) n (B.disk x) (B.weight x)
    (B.relations x) (B.decomposition x))).2.2 ψ hs hw

def packetWitness (B : DiskBank X n (A:=A) (I:=I)) :
    (A →₀ ℚ) →ₗ[ℚ] cocycles X n :=
  Finsupp.linearCombination ℚ (atomWitness X n B)

def packetClass (B : DiskBank X n (A:=A) (I:=I)) :
    (A →₀ ℚ) →ₗ[ℚ] singularCohomologyOf X n :=
  (classOfCocycle X n).comp (packetWitness X n B)

@[simp] theorem packetClass_unit (B : DiskBank X n (A:=A) (I:=I)) (x:A) :
    packetClass X n B (Finsupp.single x 1) = atomClass X n B x := by
  simp [packetClass, packetWitness, atomClass]

/-- A separately defined owner map agrees with this canonical map if and only
if the owner supplies the same authenticated normalization on each atom.
This is not automatic for a bare arbitrary cycle-class field. -/
theorem packetClass_compare (B : DiskBank X n (A:=A) (I:=I))
    (cl : (A →₀ ℚ) →ₗ[ℚ] singularCohomologyOf X n)
    (ψ : A → cocycles X n)
    (hclass : ∀ x, cl (Finsupp.single x 1) = classOfCocycle X n (ψ x))
    (hs : ∀ x a, (ψ x).val.hom (complementChain X (B.support x) n a) = 0)
    (hw : ∀ x i, (ψ x).val.hom (B.disk x i) = B.weight x i) :
    cl = packetClass X n B := by
  apply Finsupp.lhom_ext'
  intro x
  ext q
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [← Finsupp.smul_single_one, map_smul, map_smul, packetClass_unit, hclass,
    atomClass_unique X n B x (ψ x) (hs x) (hw x)]

/-- Exact detector kernel on genuine packets; no target direction is
used to select the normalized atoms. -/
theorem packetClass_zero_iff (B : DiskBank X n (A:=A) (I:=I)) (a : A →₀ ℚ) :
    packetClass X n B a = 0 ↔
      ∀ z : cycles X n, cochainRead X n (packetWitness X n B a) z = 0 := by
  constructor
  · intro h z
    exact boundary_blind X n _ h z
  · intro h
    exact closed_blind_is_boundary X n _ h

#print axioms packetClass_compare
#print axioms packetClass_zero_iff
end GSTNativeCanonicalPacketClass
