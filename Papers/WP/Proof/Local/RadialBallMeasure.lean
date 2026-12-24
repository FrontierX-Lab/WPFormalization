import Papers.WP.Proof.Local.RadialUnmarkedSphere
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneRadialLaw
import Batteries.Tactic.OpenPrivate

/-! Radial laws on closed balls and measurability for a varying two-sided plane code. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped Topology ENNReal NNReal unitInterval

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open WP.V5.Brownian WP.V5.Brownian.TangentCoding WP.V5.MeasuredGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem radialLaw_iso {X Y : PointedMeasured} (h : RootedMeasuredIsometry X Y) :
    radialLaw X = radialLaw Y := by
  obtain ⟨f, hr, hm⟩ := h
  have hd : Measurable (fun x : Y => dist x Y.root) :=
    (continuous_id.dist continuous_const).measurable
  unfold radialLaw
  rw [← hm, Measure.map_map hd f.continuous.measurable]
  apply congrArg (Measure.map · _)
  funext x
  rw [Function.comp_apply, ← hr, f.dist_eq]

theorem radialLaw_ball (X : PointedMeasured) (r : ℝ≥0) :
    radialLaw (closedBallSpace X r) = (radialLaw X).restrict (Iic (r : ℝ)) := by
  have hd : Measurable (fun x : X => dist x X.root) :=
    (continuous_id.dist continuous_const).measurable
  unfold radialLaw
  rw [Measure.restrict_map hd measurableSet_Iic]
  change _ = (X.measure.restrict (closedBall X.root (r : ℝ))).map (fun x => dist x X.root)
  rw [← closedBallSpace_measure X r, Measure.map_map hd measurable_subtype_coe]
  rfl

theorem measurableSet_local_ac {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω × ℝ → ℝ) (hf : Measurable f) (r : ℝ) :
    MeasurableSet {w : Ω | ((volume : Measure ℝ).map (fun t => f (w,t))).restrict (Iic r) ≪
      (volume : Measure ℝ)} := by
  obtain ⟨v, hv, ha, hb⟩ := exists_isFiniteMeasure_absolutelyContinuous (volume : Measure ℝ)
  let K := ((Kernel.prod Kernel.id (Kernel.const Ω v)).map f).restrict
    (measurableSet_Iic (a := r))
  have he (x : Ω) : K x = (v.map (fun t => f (x, t))).restrict (Iic r) := by
    rw [show K = _ from rfl, Kernel.restrict_apply, Kernel.map_apply _ hf, Kernel.prod_apply,
      Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod, Measure.map_map hf
      measurable_prodMk_left]
    rfl
  refine (Kernel.measurableSet_absolutelyContinuous K (Kernel.const Ω v)).congr ?_
  ext x
  have hfx : Measurable (fun t => f (x,t)) := hf.comp measurable_prodMk_left
  simp only [mem_ofPred_eq, he, Kernel.const_apply]
  exact ⟨fun h => ((ha.map hfx).restrict _).trans (h.trans hb),
    fun h => ((hb.map hfx).restrict _).trans (h.trans ha)⟩

open private planeRootDistance measurable_planeRootDistance from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneRadialLaw

theorem plane_radialLaw (w : NonnegativeProperPlanePaths) :
    radialLaw (labelledPlane w.val).toPointedMeasured = (volume : Measure ℝ).map
      (planeRootDistance w) := by
  let X := labelledPlane w.val
  have hd : Measurable (fun x : X => dist x X.root) :=
    (continuous_id.dist continuous_const).measurable
  change ((volume : Measure ℝ).map (planeCodeProjection w.val.val.1 w.val.val.2)).map
    (fun x : X => dist x X.root) = _
  rw [Measure.map_map hd (continuous_planeCodeProjection _ _ w.val.val.2.continuous).measurable]
  rfl

def planeDensityEvent (r : ℝ≥0) : Set NonnegativeProperPlanePaths :=
  {w | (radialLaw (labelledPlane w.val).toPointedMeasured).restrict (Iic (r : ℝ)) ≪
    (volume : Measure ℝ)}

theorem measurableSet_planeDensityEvent (r : ℝ≥0) : MeasurableSet (planeDensityEvent r) := by
  unfold planeDensityEvent
  simp_rw [plane_radialLaw]
  exact measurableSet_local_ac _ measurable_planeRootDistance r

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
