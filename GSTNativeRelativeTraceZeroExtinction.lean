import GSTNativeDetectorCyclePairing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Exact trace-zero sector for a true finite-sheet relative chain
comparison. The trace, transfer, and chain-square equations are
independent genuine geometric receipts. No relative homology vanishing
is asserted from local monodromy or numerical sheet labels. -/
noncomputable section
namespace GSTNativeRelativeTraceZeroExtinction
variable {C D E B F G:Type*}
 [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]
 [AddCommGroup E] [Module ℚ E] [AddCommGroup B] [Module ℚ B]
 [AddCommGroup F] [Module ℚ F] [AddCommGroup G] [Module ℚ G]

def traceZeroProj (d:ℚ) (tr:C→ₗ[ℚ]B) (lift:B→ₗ[ℚ]C) : C→ₗ[ℚ]C :=
  LinearMap.id - d⁻¹ • lift.comp tr

theorem traceZeroProj_trace (d:ℚ) (hd:d≠0) (tr:C→ₗ[ℚ]B) (lift:B→ₗ[ℚ]C)
    (h:tr.comp lift=d • LinearMap.id) (c:C) :
    tr (traceZeroProj d tr lift c)=0 := by
  have he:=LinearMap.congr_fun h (tr c)
  change tr (lift (tr c))=d • tr c at he
  change tr (c-d⁻¹ • lift (tr c))=0
  rw [map_sub,map_smul,he,smul_smul,inv_mul_cancel₀ hd,one_smul,sub_self]

theorem traceZeroProj_fixed (d:ℚ) (tr:C→ₗ[ℚ]B) (lift:B→ₗ[ℚ]C)
    (c:C) (hc:tr c=0) : traceZeroProj d tr lift c=c := by
  change c-d⁻¹ • lift (tr c)=c
  rw [hc,map_zero,smul_zero,sub_zero]

theorem traceZeroProj_idempotent (d:ℚ) (hd:d≠0) (tr:C→ₗ[ℚ]B) (lift:B→ₗ[ℚ]C)
    (h:tr.comp lift=d • LinearMap.id) :
    (traceZeroProj d tr lift).comp (traceZeroProj d tr lift)=traceZeroProj d tr lift := by
  apply LinearMap.ext
  intro c
  exact traceZeroProj_fixed d tr lift _ (traceZeroProj_trace d hd tr lift h c)

theorem traceZeroProj_chain (d:ℚ) (tr:C→ₗ[ℚ]B) (lift:B→ₗ[ℚ]C)
    (tr':D→ₗ[ℚ]F) (lift':F→ₗ[ℚ]D)
    (bc:C→ₗ[ℚ]D) (bb:B→ₗ[ℚ]F)
    (htr:tr'.comp bc=bb.comp tr) (hlift:bc.comp lift=lift'.comp bb) :
    bc.comp (traceZeroProj d tr lift)=(traceZeroProj d tr' lift').comp bc := by
  apply LinearMap.ext
  intro c
  change bc (c-d⁻¹ • lift (tr c))=bc c-d⁻¹ • lift' (tr' (bc c))
  have ha:=LinearMap.congr_fun hlift (tr c)
  have hb:=LinearMap.congr_fun htr c
  change bc (lift (tr c))=lift' (bb (tr c)) at ha
  change tr' (bc c)=bb (tr c) at hb
  rw [map_sub,map_smul,ha,hb]

/-- Genuine relative cycles with base trace boundary can be corrected
by the actual transferred boundary to give a trace-zero representative.
If the true kernel complex is exact in the target degree, the original
relative cycle is a boundary. -/
theorem extinction_from_relative_kernel
    (d:ℚ) (hd:d≠0)
    (bc:C→ₗ[ℚ]D) (inc:E→ₗ[ℚ]C)
    (bb:B→ₗ[ℚ]F) (binc:G→ₗ[ℚ]B)
    (tr:C→ₗ[ℚ]B) (lift:B→ₗ[ℚ]C)
    (tr':D→ₗ[ℚ]F) (lift':F→ₗ[ℚ]D)
    (up:G→ₗ[ℚ]E)
    (h:tr.comp lift=d•LinearMap.id)
    (hl:inc.comp up=lift.comp binc)
    (hzero:bc.comp inc=0)
    (hex:∀ c:C,bc c=0→tr c=0→c∈LinearMap.range inc)
    (z:C) (hz:bc z=0) (htrace:tr z∈LinearMap.range binc) :
    z∈LinearMap.range inc := by
  obtain ⟨b,hb⟩:=htrace
  let w := d⁻¹ • up b
  have hwi : inc w=d⁻¹ • lift (tr z) := by
    change inc (d⁻¹ • up b)=_
    rw [map_smul]
    have hh:=LinearMap.congr_fun hl b
    change inc (up b)=lift (binc b) at hh
    rw [hh,hb]
  let z' := traceZeroProj d tr lift z
  have he : z'=z-inc w := by
    change z-d⁻¹ • lift (tr z)=_
    rw [hwi]
  have hcz : bc z'=0 := by
    rw [he,map_sub,hz]
    have h0 : bc (inc w)=0:=LinearMap.congr_fun hzero w
    rw [h0,sub_zero]
  have htz : tr z'=0:=traceZeroProj_trace d hd tr lift h z
  obtain ⟨a,ha⟩:=hex z' hcz htz
  refine ⟨a+w,?_⟩
  rw [map_add,ha,he]
  abel

#print axioms traceZeroProj_idempotent
#print axioms traceZeroProj_chain
#print axioms extinction_from_relative_kernel
end GSTNativeRelativeTraceZeroExtinction
