import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereActualAreaTransport
import Papers.WP.Proof.Geometry.RootedGPProjectionTransport

/-! The actual full-area and projected-area sphere carriers have vanishing
rooted GP cost. The original common subset of the full surface and its
augmented trimming supplies the compatible metric. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Brownian

open Set MeasureTheory Metric WP.V5.MeasuredGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [Fintype (ParabolicCuspClass Γ)]

/-- The untrimmed (Y.13) source in its literal scaled metric, with raw area
and original root. -/
def originalSphereScaledFullPointedMeasured (o : OrbitSurface Γ) (s : ℝ) (hs : 0<s) :
    PointedMeasured where
  Carrier := OrbitSurface Γ
  metric := positiveScaledMetric s hs
  measurable := inferInstance
  borel := inferInstance
  root := o
  measure := (OrbitSurface.area Γ univ)⁻¹ • OrbitSurface.area Γ

/-- The untrimmed full-area and compact projected-area original sphere
laws have vanishing rooted GP cost at the shrinking distance scale.
The bound permits the original area sample to fall inside a removed cusp. -/
theorem original_sphere_full_area_rooted_gp_le_sqrt_scale
    (o : OrbitSurface Γ) (hArea : OrbitSurface.area Γ univ ≠ ⊤)
    (s : ℝ) (hs : 0<s) :
    compactGP (originalSphereScaledFullPointedMeasured Γ o s hs)
      (originalSphereScaledTrimPointedMeasured Γ o hArea s hs).toPointedMeasured ≤ Real.sqrt s := by
  let X := originalSphereScaledFullPointedMeasured Γ o s hs
  let Y := (originalSphereScaledTrimPointedMeasured Γ o hArea s hs).toPointedMeasured
  let T : X → Y := originalSphereTrimProjection Γ o
  let f : Y → X := Subtype.val
  have hf : Isometry f := Isometry.of_dist_eq (fun _ _ => rfl)
  have hT : Measurable T := original_sphere_trim_projection_measurable Γ o
  have hProj : X.measure.map T = Y.measure := by
    have hDep : Y.measure = (1:ℝ≥0∞) • X.measure.map T := rfl
    rw [hDep,one_smul]
  let η := Real.sqrt s
  have hη : 0≤η := Real.sqrt_nonneg _
  have hTail : X.measure {x | η < dist x (f (T x))} ≤ ENNReal.ofReal η :=
    original_sphere_scaled_cusp_depth_bound Γ hArea s hs
  exact rooted_gp_le_of_finite_projection X Y f hf rfl T hT hProj η hη hTail

/-- The original finite-sphere scale is precisely the negative quarter
power of the contour size. Its native full-area cost is at most the
negative eighth power, uniformly in the root and the finite orbit. -/
theorem original_sphere_full_area_rooted_gp_at_quarter_scale
    (o : OrbitSurface Γ) (hArea : OrbitSurface.area Γ univ ≠ ⊤)
    (n : ℕ) (hn : 0<n) :
    let s := (n:ℝ)^(-(1/4:ℝ))
    let hs : 0<s := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
    compactGP (originalSphereScaledFullPointedMeasured Γ o s hs)
      (originalSphereScaledTrimPointedMeasured Γ o hArea s hs).toPointedMeasured ≤
        (n:ℝ)^(-(1/8:ℝ)) := by
  intro s hs
  have h := original_sphere_full_area_rooted_gp_le_sqrt_scale Γ o hArea s hs
  have hScale : Real.sqrt s = (n:ℝ)^(-(1/8:ℝ)) := by
    dsimp only [s]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  exact h.trans_eq hScale

end WP.V5.Brownian
