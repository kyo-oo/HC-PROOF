import GSTHodgeTriangularDischarge
import GSTHodgeProofScope

/-! The active audit target no longer imports experimental finite worlds.
These declarations check the original-X implication and the scope regression
without substituting a model as the source of either. -/

open GSTProjectiveOverC GSTGeometricRealizationStage2G

namespace GSTHodgeProofSpine

theorem triangular_originalX_both_forms (data : HodgeDataFamily)
    (h : ∀ V p, GSTTriangularAt V (data V) p) :
    HodgeConclusion data :=
  closeFamily data (fun V => gst_of_triangular (h V))

#check GSTTriangularFrame.cyclic
#check zeroWordCertificate
#check noOrbitLawForZeroCycleClass
#print axioms triangular_originalX_both_forms

end GSTHodgeProofSpine
