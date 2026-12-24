import Papers.WP.Proof.Spectral.Funnel.PingPong.ParabolicFreeAction
import Papers.WP.Proof.Spectral.Hecke.Definitions

/-! Exact adapters to the existing literal source objects. Finite core, two
cusps, one funnel, primitive waist and native F_s filling are still separate. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving WP.V5.Local WP.V5.Local.Representation
open scoped UpperHalfPlane MatrixGroups

lemma twoParabolicSLGroup_eq_range (w : ℝ) :
    twoParabolicSLGroup w=(sourceHom w).range := (sourceHom_range w).symm

theorem twoParabolicSLGroup_discrete (w : ℝ) (hw : 2 < w) :
    DiscreteTopology (twoParabolicSLGroup w) := by
  rw [twoParabolicSLGroup_eq_range]
  exact sourceSLGroup_discrete w hw

theorem twoParabolicSLGroup_free (w : ℝ) (hw : 2 < w) :
    IsCancelSMul (twoParabolicSLGroup w) ℍ := by
  rw [twoParabolicSLGroup_eq_range]
  exact sourceSLGroup_free w hw

lemma source_waist_parameter_gt_two (s : ℝ) (hs : 0 < s) :
    2 < 2*Real.cosh (s/4) := by
  have h:=Real.one_lt_cosh.mpr (by linarith : s/4 ≠ 0)
  linarith

theorem parabolicSurfaceGroup_free (w : ℝ) (hw : 2 < w) :
    IsCancelSMul (parabolicSurfaceGroup w hw).val.group ℍ := sourcePSLGroup_free w hw

/-- Actual closed effective source subgroup at the physical waist parameter.
This is a group construction, not an assertion of native pants topology. -/
def sourceParabolicAtWaist (s : ℝ) (hs : 0 < s) : SurfaceGroup :=
  parabolicSurfaceGroup (2*Real.cosh (s/4)) (source_waist_parameter_gt_two s hs)

def sourceCoherentLiftAtWaist (s : ℝ) (hs : 0 < s) :
    SL2Lift (sourceParabolicAtWaist s hs).val.group :=
  parabolicCoherentLift (2*Real.cosh (s/4)) (source_waist_parameter_gt_two s hs)

lemma sourceCoherentLiftAtWaist_group (s : ℝ) (hs : 0 < s) :
    (sourceCoherentLiftAtWaist s hs).group=twoParabolicSLGroup (2*Real.cosh (s/4)) :=
  (twoParabolicSLGroup_eq_range _).symm

/-- The source's actual old quotient now has a genuine free covering map. -/
theorem funnelOrbit_projection_isCoveringMap (s : ℝ) (hs : 0 < s) :
    IsCoveringMap (WP.Geometry.HyperbolicModel.OrbitSurface.projection
      (twoParabolicSLGroup (2*Real.cosh (s/4)))) := by
  let _ := twoParabolicSLGroup_discrete _ (source_waist_parameter_gt_two s hs)
  let _ := twoParabolicSLGroup_free _ (source_waist_parameter_gt_two s hs)
  exact WP.Geometry.HyperbolicModel.OrbitSurface.projection_isCoveringMap _

end WP.V5.Spectral.FunnelPingPongProof
