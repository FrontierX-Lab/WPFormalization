import Papers.WP.Proof.Geometry.ActualPantsWaistAnchor.Frame
import Papers.WP.Proof.Geometry.HyperbolicAxisUniqueness

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PantsWaistAnchor
open Set WP.V5.Task2.CriticalMoving WP.V5.Stage1.PantsGeneratingPair
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar

/-- Literal frame at the physical waist parameter. -/
def waistFrame (s:ℝ) (hs:0<s) : SL(2,ℝ):=
  endpointFrame (Real.exp (-s/4)) (Real.exp (s/4)) (source_endpoints_order s hs)

def waistAxis (s:ℝ) (hs:0<s) : ℝ→ℍ:=conjugateAxis (waistFrame s hs)

lemma waistAxis_isometry (s:ℝ) (hs:0<s) : Isometry (waistAxis s hs) := isometry_conjugateAxis _

/-- The ORIGINAL negative SL matrix acts with the EXACT positive physical
period s on this same axis. No independent period is assigned. -/
lemma actual_AB_axis_translates (s:ℝ) (hs:0<s) (t:ℝ) :
    generatingWord (2*Real.cosh (s/4)) 1 • waistAxis s hs t=waistAxis s hs (t+s) := by
  rw [actual_AB_endpoint_frame s hs,neg_smul]
  exact conjugate_axis _ _ _

lemma actual_AB_physical_length (s:ℝ) (hs:0<s) :
    translationLength (generatingWord (2*Real.cosh (s/4)) 1)=s := by
  rw [actual_AB_endpoint_frame s hs,translationLength_neg]
  change translationLength (waistFrame s hs*diagonal s*(waistFrame s hs)⁻¹)=s
  rw [translationLength_conjugate_diagonal,abs_of_pos hs]

lemma actual_AB_axis_range (s:ℝ) (hs:0<s) :
    range (waistAxis s hs)=range (Classification.hyperbolicAxis
      (generatingWord (2*Real.cosh (s/4)) 1)
      (generating_word_hyperbolic _ (WP.V5.Spectral.FunnelPingPongProof.source_waist_parameter_gt_two s hs) 1 (by norm_num))) := by
  obtain ⟨c,hc⟩:=Uniqueness.axis_eq_shift _
    (generating_word_hyperbolic _ (WP.V5.Spectral.FunnelPingPongProof.source_waist_parameter_gt_two s hs) 1 (by norm_num))
    (waistAxis s hs) (waistAxis_isometry s hs) s hs (actual_AB_axis_translates s hs)
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t+c,(hc t).symm⟩
  · rintro ⟨t,rfl⟩
    refine ⟨t-c,?_⟩
    rw [hc]
    congr 1
    ring

end WP.V5.Stage1.PantsWaistAnchor
