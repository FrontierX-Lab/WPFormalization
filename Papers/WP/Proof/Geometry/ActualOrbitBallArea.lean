import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Papers.WP.Proof.Geometry.PoincareBallArea

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open MeasureTheory Set Metric
namespace WP.Geometry.HyperbolicModel.OrbitSurface
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem projection_injOn_ball_of_displacement (z:ℍ) (r:ℝ)
    (hsep:∀γ:Γ,γ≠1→2*r≤dist z (γ • z)) :
    Set.InjOn (projection Γ) (Metric.ball z r) := by
  intro x hx y hy hxy
  obtain ⟨γ,hγ⟩ := (projection_eq_iff Γ x y).mp hxy
  by_cases he:γ=1
  · simpa [he] using hγ
  · have hbound := dist_triangle z (γ • x) (γ • z)
    rw [(isometry_action Γ γ).dist_eq,hγ,dist_comm z y] at hbound
    have hx' : dist x z<r := hx
    have hy' : dist y z<r := hy
    have := hsep γ he
    linarith

/-- Exact area for the existing actual orbit measure, whenever the center's
nontrivial deck displacement is at least twice the radius. -/
theorem area_ball_of_displacement (z:ℍ) (r:ℝ) (hr:0≤r)
    (hsep:∀γ:Γ,γ≠1→2*r≤dist z (γ • z)) :
    area Γ (Metric.ball (projection Γ z) r)=
      ENNReal.ofReal (2*Real.pi*(Real.cosh r-1)) := by
  rw [←image_ball_projection,area_image Γ measurableSet_ball
    (projection_injOn_ball_of_displacement Γ z r hsep)]
  exact WP.Geometry.HyperbolicArea.volume_ball z r hr

/-- The original thick-point numerical radius, on the same actual quotient. -/
theorem area_ball_of_thick_displacement (z:ℍ)
    (hthick:∀γ:Γ,γ≠1→(2:ℝ)*(1/4)≤dist z (γ • z))
    (r:ℝ) (hr:0≤r) (hrε:r≤1/4) :
    area Γ (Metric.ball (projection Γ z) r)=
      ENNReal.ofReal (2*Real.pi*(Real.cosh r-1)) := by
  apply area_ball_of_displacement Γ z r hr
  intro γ hγ
  exact (mul_le_mul_of_nonneg_left hrε (by norm_num)).trans (hthick γ hγ)

end WP.Geometry.HyperbolicModel.OrbitSurface
