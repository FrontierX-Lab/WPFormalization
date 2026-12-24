import Papers.WP.Proof.Analysis.CuspAnnulusTrace.RealTrace
import Papers.WP.Proof.Analysis.CuspHardy.Complex

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.CuspTrace
open Set MeasureTheory
open scoped _root_.Topology

/-- The true complex-valued trace, using both components with their original
normalization. No real eigenfunction or half-area convention is imposed. -/
theorem complex_annulus_trace (a:ℝ) (ha:0<a) (f fp:ℝ→ℂ)
    (hf:∀u∈Icc (-a) 0,HasDerivAt f (fp u) u)
    (hfp:ContinuousOn fp (Icc (-a) 0)) :
    ‖f 0‖^2 ≤ (2/a)*(∫u in (-a)..0,‖f u‖^2)+a*(∫u in (-a)..0,‖fp u‖^2) := by
  have hfre:∀u∈Icc (-a) 0,HasDerivAt (fun x=>(f x).re) (fp u).re u:=by
    intro u hu;exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hf u hu)
  have hfim:∀u∈Icc (-a) 0,HasDerivAt (fun x=>(f x).im) (fp u).im u:=by
    intro u hu;exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hf u hu)
  have hcre:=Complex.continuous_re.comp_continuousOn hfp
  have hcim:=Complex.continuous_im.comp_continuousOn hfp
  have hr:=real_annulus_trace a ha _ _ hfre hcre
  have hi:=real_annulus_trace a ha _ _ hfim hcim
  have hord:-a ≤ (0:ℝ):=by linarith
  have hfr:ContinuousOn (fun x=>(f x).re) (Icc (-a) 0):=
    fun u hu=>(hfre u hu).continuousAt.continuousWithinAt
  have hfi:ContinuousOn (fun x=>(f x).im) (Icc (-a) 0):=
    fun u hu=>(hfim u hu).continuousAt.continuousWithinAt
  simp_rw [WP.V5.Spectral.CuspHardy.complex_norm_sq_split]
  have hsf:(∫u in (-a)..0,(f u).re^2+(f u).im^2)=
      (∫u in (-a)..0,(f u).re^2)+(∫u in (-a)..0,(f u).im^2):=
    intervalIntegral.integral_add ((hfr.pow 2).intervalIntegrable_of_Icc hord)
      ((hfi.pow 2).intervalIntegrable_of_Icc hord)
  have hsp:(∫u in (-a)..0,(fp u).re^2+(fp u).im^2)=
      (∫u in (-a)..0,(fp u).re^2)+(∫u in (-a)..0,(fp u).im^2):=
    intervalIntegral.integral_add ((hcre.pow 2).intervalIntegrable_of_Icc hord)
      ((hcim.pow 2).intervalIntegrable_of_Icc hord)
  rw [hsf,hsp]
  linarith only [hr,hi]

end WP.V5.Spectral.CuspTrace
