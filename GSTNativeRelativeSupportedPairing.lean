import GSTNativeRelativeDetectorDecomposition
import GSTNativeRelativeReadPairingCore

noncomputable section
namespace GSTNativeRelativeSupportedPairing
open GSTNativeRelativeReadPairingCore
open CategoryTheory AlgebraicTopology GSTNativeSingularDetectorChain
open GSTNativeRelativeDetectorDecomposition

abbrev Ch (X:TopCat.{0}) (n:ℕ):=(singularChainsOf X).X n
abbrev d (X:TopCat.{0}) (n:ℕ):Ch X (n+1)→ₗ[ℚ]Ch X n :=
  ((singularChainsOf X).d (n+1) n).hom
abbrev UChain (X:TopCat.{0}) (R:Set X) (n:ℕ) :=
  LinearMap.range (complementChain X R n).hom

/-- Literal singular relative cycle and boundary submodules. These are
definitionally the closedCycles and closedBoundaries of the earlier
closed-carrier excision construction, without its entire import cone. -/
def actualRelativeCycles (X:TopCat.{0}) (R:Set X) (n:ℕ) :=
  (UChain X R n).comap (d X n)
def actualRelativeBoundaries (X:TopCat.{0}) (R:Set X) (n:ℕ) :=
  LinearMap.range (d X (n+1)) ⊔ UChain X R (n+1)

/-- Reader duality for the literal closed-carrier singular pair.
The quotient in its domain is by genuine supported coboundaries,
as proved by actual_relative_primitive below. -/
def actualRelativePairing (X:TopCat.{0}) (R:Set X) (n:ℕ) :=
  relativePairingEquiv (actualRelativeCycles X R n) (actualRelativeBoundaries X R n)

theorem actual_relative_primitive (X:TopCat.{0}) (R:Set X) (n:ℕ)
    (φ:annihilator (actualRelativeBoundaries X R n)) :
    φ∈LinearMap.ker (relativeRead (actualRelativeCycles X R n) (actualRelativeBoundaries X R n)) ↔
      ∃ χ:Ch X n→ₗ[ℚ]ℚ,(∀ v∈UChain X R n,χ v=0) ∧ χ.comp (d X n)=φ.val :=
  relative_blind_iff_supported_primitive (d X n) _ _ φ

#print axioms actualRelativePairing
#print axioms actual_relative_primitive
end GSTNativeRelativeSupportedPairing
