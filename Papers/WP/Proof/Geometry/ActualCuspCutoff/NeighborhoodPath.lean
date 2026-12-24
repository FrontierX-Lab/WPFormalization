import Papers.WP.Proof.Geometry.ActualCuspCutoff.NeighborhoodFactor
import Papers.WP.Proof.Geometry.ActualCuspCutoff.HyperbolicSegment
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.OldProjection.ProjectedLength

/-! The modified path length bound on an ORIGINAL old-metric ball
centred at a point of the target cusp's closed tail. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.UniformInjectivityPath WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- Exact old-to-new distance control on the old metric ball around ANY
point in the closure of the target cusp, including its genuine boundary.
The path and its length take place on the original source and original filling. -/
theorem actual_intrinsic_dist_from_closed_cusp (j : Fin C.atlas.count)
    (p q : OrbitSurface C.lift.group)
    (hp : p ∈ closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))) :
    intrinsicEDist (actualWeight C) (oldPoint C.lift.group p) (oldPoint C.lift.group q) ≤
      ENNReal.ofReal (Real.exp (dist p q)*dist p q) := by
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective C.lift.group p
  obtain ⟨w,rfl⟩ := OrbitSurface.projection_surjective C.lift.group q
  obtain ⟨g,hg⟩ := OrbitSurface.exists_dist_projection_eq C.lift.group z w
  let d := dist z (g • w)
  obtain ⟨γ,h0,h1,hSmooth,hDist,hSpeed⟩ := smooth_original_hyperbolic_segment z (g • w)
  let α (t : ℝ) := (γ t : ℂ)
  have hPath := intrinsicEDist_le_old_projection_integral C α hSmooth (fun t => (γ t).im_pos)
  have hProj (t : ℝ) : oldProjection C (α t) = oldPoint C.lift.group (OrbitSurface.projection C.lift.group (γ t)) := by
    simp only [α,oldProjection,UpperHalfPlane.ofComplex_apply]
  rw [hProj,hProj,h0,h1,OrbitSurface.projection_smul] at hPath
  rw [hg]
  apply hPath.trans
  have hm : volume (Icc (0:ℝ) 1) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  calc
    _ ≤ ∫⁻ _ in Icc (0:ℝ) 1, ENNReal.ofReal (Real.exp d*d) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      apply ENNReal.ofReal_le_ofReal
      have hInfl := actual_modified_length_near_cusp C j z (γ t) hp
      rw [←h0,hDist,abs_of_nonneg ht.1] at hInfl
      have hBound : Real.sqrt (oldModifiedFactor C (OrbitSurface.projection C.lift.group (γ t))) ≤ Real.exp d :=
        hInfl.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_left dist_nonneg ht.2))
      have hcoef : Real.sqrt (oldWeight C (α t))*(γ t).im =
          Real.sqrt (oldModifiedFactor C (OrbitSurface.projection C.lift.group (γ t))) := by
        simp only [oldWeight,α,UpperHalfPlane.ofComplex_apply,UpperHalfPlane.coe_im]
        rw [Real.sqrt_div
          (oldModifiedFactor_positive C _).le,Real.sqrt_sq_eq_abs,abs_of_pos (γ t).im_pos]
        exact div_mul_cancel₀ _ (γ t).im_ne_zero
      have he : ‖fderiv ℝ α t 1‖ = (γ t).im*d := hSpeed t
      rw [he,←mul_assoc,hcoef]
      exact mul_le_mul_of_nonneg_right hBound dist_nonneg
    _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ,hm,mul_one]

end WP.V5.Spectral.PlanarCutoffs
