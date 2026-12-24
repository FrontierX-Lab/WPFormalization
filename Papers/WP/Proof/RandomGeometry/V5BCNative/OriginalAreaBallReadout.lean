import Papers.WP.Proof.Local.BallBorel.QuotientCoordinates
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Area

/-! The physical area of a closed ball is Borel at the actual sampled
upstairs root. The same readout applies to every coherent lifted quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Brownian
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BallBorel
open WP.V5.Stage1.NativeQuotient

/-- The upstairs readout uses the literal deck orbit and the same
Dirichlet transversal that defines physical quotient area. -/
def rootedClosedBallArea (Γ : SurfaceGroup) (z : ℍ) (r : ℝ) : ℝ≥0∞ :=
  (volume : Measure ℍ) {w | w ∈ dirichletDomain Γ ∧ orbitDistance Γ w z ≤ r}

/-- Joint Borel readout of closed ball area in the native group, the lifted
physical root, and the actual observation radius. -/
theorem measurable_rootedClosedBallArea {Ω : Type*} [MeasurableSpace Ω]
    {G : Ω → SurfaceGroup} {z : Ω → ℍ} {r : Ω → ℝ}
    (hG : Measurable G) (hz : Measurable z) (hr : Measurable r) :
    Measurable (fun ω => rootedClosedBallArea (G ω) (z ω) (r ω)) := by
  have hDom : MeasurableSet {p : Ω × ℍ | p.2 ∈ dirichletDomain (G p.1)} :=
    (hG.comp measurable_fst |>.prodMk measurable_snd) measurableSet_dirichletDomain_joint
  have hDist : Measurable (fun p : Ω × ℍ => orbitDistance (G p.1) p.2 (z p.1)) :=
    measurable_orbitDistance_of_measurable (hG.comp measurable_fst) measurable_snd
      (hz.comp measurable_fst)
  have hSet : MeasurableSet {p : Ω × ℍ | p.2 ∈ dirichletDomain (G p.1) ∧
      orbitDistance (G p.1) p.2 (z p.1) ≤ r p.1} :=
    hDom.inter (measurableSet_le hDist (hr.comp measurable_fst))
  exact measurable_measure_prodMk_left hSet

/-- On the original coherent lift, the same Borel readout is the full
hyperbolic area of the genuine metric closed ball. -/
theorem lifted_rootedClosedBallArea_eq (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] (z : ℍ) (r : ℝ) :
    WP.Geometry.HyperbolicModel.OrbitSurface.area l.group
      (closedBall (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z) r) =
    rootedClosedBallArea Γ z r := by
  let proj := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
  rw [WP.Geometry.HyperbolicModel.OrbitSurface.area_eq_map_restrict l.group
    (dirichletDomain_isFundamental Γ l)]
  change ((volume : Measure ℍ).restrict (dirichletDomain Γ)).map proj
    (closedBall (proj z) r) = _
  have hm : Measurable proj := WP.Geometry.HyperbolicModel.OrbitSurface.measurable_projection _
  rw [Measure.map_apply hm isClosed_closedBall.measurableSet,
    Measure.restrict_apply (hm isClosed_closedBall.measurableSet)]
  unfold rootedClosedBallArea
  congr 1
  ext w
  simp only [mem_inter_iff, mem_preimage, mem_closedBall, mem_ofPred_eq]
  have hd : dist (proj w) (proj z) = orbitDistance Γ w z := by
    change Metric.infDist w (MulAction.orbit l.group z) = _
    rw [WP.V5.Task2.CriticalMoving.Joint.lift_orbit Γ l]
    rfl
  rw [hd, and_comm]

end WP.V5.Brownian
