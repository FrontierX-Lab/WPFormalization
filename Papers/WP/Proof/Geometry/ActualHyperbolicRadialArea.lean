import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Papers.WP.Proof.Geometry.SemiIdealBoundary
import Math.Geometry.PoincareAreaBasic

/-! The actual full area on a hyperbolic orbit surface has no mass on
distance spheres. This includes the untrimmed finite and infinite surfaces. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Geometry.HyperbolicModel.OrbitSurface

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

private theorem upperHalfPlane_volume_sphere (o : ℍ) (r : ℝ) :
    volume (sphere o r) = 0 := by
  let p : ℂ := ⟨o.re, o.im * Real.cosh r⟩
  let R := |o.im * Real.sinh r|
  have hSub : sphere o r ⊆ UpperHalfPlane.coe ⁻¹' sphere p R := by
    intro z hz
    have he : dist z o = r := hz
    have hD := UpperHalfPlane.cosh_dist' z o
    rw [he] at hD
    have hDen : 0 < 2 * z.im * o.im := by positivity
    have h := (eq_div_iff hDen.ne').mp hD
    have hC := congrArg (fun t : ℝ => o.im^2 * t) (Real.cosh_sq_sub_sinh_sq r)
    change dist (z : ℂ) p = R
    rw [dist_eq_norm, ←sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), Complex.sq_norm]
    change Complex.normSq ((z : ℂ)-p) = |o.im*Real.sinh r|^2
    rw [sq_abs,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,p,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
    nlinarith only [h,hC]
  exact measure_mono_null hSub
    (WP.Geometry.HyperbolicGaussBonnet.volume_coe_preimage_null (Measure.addHaar_sphere volume p R))

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A quotient sphere lifts into a countable union of the true upstairs
spheres, using attainment of the orbit distance even at the cut locus. -/
theorem area_sphere_zero (o : OrbitSurface Γ) (r : ℝ) : area Γ (sphere o r) = 0 := by
  obtain ⟨w,rfl⟩ := projection_surjective Γ o
  rw [area_apply Γ isClosed_sphere.measurableSet]
  apply measure_mono_null (t := ⋃ γ : Γ, sphere (γ⁻¹ • w) r)
  · intro z hz
    have hZ : dist (projection Γ z) (projection Γ w) = r := hz.1
    obtain ⟨γ,hγ⟩ := exists_dist_projection_eq Γ w z
    refine mem_iUnion.mpr ⟨γ,?_⟩
    change dist z (γ⁻¹ • w) = r
    calc
      _ = dist (γ • z) (γ • (γ⁻¹ • w)) := ((isometry_action Γ γ).dist_eq _ _).symm
      _ = r := by rw [smul_inv_smul, dist_comm, ←hγ, dist_comm]; exact hZ
  · exact measure_iUnion_null (fun γ => upperHalfPlane_volume_sphere (γ⁻¹ • w) r)

theorem area_closedBall_eq_ball (o : OrbitSurface Γ) (r : ℝ) :
    area Γ (closedBall o r) = area Γ (ball o r) := by
  rw [←closedBall_sdiff_sphere,measure_sdiff_null (area_sphere_zero Γ o r)]

theorem area_closedBall_ne_top (o : OrbitSurface Γ) (r : ℝ) :
    area Γ (closedBall o r) ≠ ⊤ := (isCompact_closedBall o r).measure_lt_top.ne

theorem area_closedBall_pos (o : OrbitSurface Γ) {r : ℝ} (hr : 0 < r) :
    0 < area Γ (closedBall o r) := by
  obtain ⟨z,rfl⟩ := projection_surjective Γ o
  obtain ⟨s,hs,hi⟩ := exists_ball_projection_isometry Γ z
  let t := min r s
  have ht : 0 < t := lt_min hr hs
  have hinj : InjOn (projection Γ) (ball z t) := by
    intro x hx y hy he
    exact congrArg Subtype.val (hi.injective (a₁ := ⟨x,(ball_subset_ball (min_le_right _ _)) hx⟩)
      (a₂ := ⟨y,(ball_subset_ball (min_le_right _ _)) hy⟩) he)
  have hp : 0 < area Γ (ball (projection Γ z) t) := by
    rw [←image_ball_projection Γ z t,area_image Γ measurableSet_ball hinj]
    exact (WP.Geometry.HyperbolicArea.volume_ball_pos_lt_top z t ht).1
  exact hp.trans_le (measure_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left _ _))))

end WP.Geometry.HyperbolicModel.OrbitSurface
