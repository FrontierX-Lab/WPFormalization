import Papers.WP.Proof.Geometry.SemiIdealGeodesics
import Papers.WP.Proof.Geometry.HyperbolicMeasure

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory InnerProductGeometry

namespace WP.Geometry.HyperbolicGaussBonnet
open HyperbolicModel

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The local angle-defect formula passes to the same actual orbit-surface
area used by `ActualSurface.quotientSurface` and the original Packing fields.
The explicit injectivity condition concerns this individual geometric piece;
no finite triangulation or Gauss--Bonnet condition is assumed or constructed. -/
theorem area_projected_semiIdealTriangle (c R a b : ℝ) (hR : 0 < R)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi)
    (hinj : InjOn (OrbitSurface.projection Γ) (semiIdealTriangle c R a b)) :
    OrbitSurface.area Γ (OrbitSurface.projection Γ '' semiIdealTriangle c R a b) =
      ENNReal.ofReal (b - a) := by
  rw [OrbitSurface.area_image Γ (isOpen_semiIdealTriangle c R a b).measurableSet hinj]
  exact volume_semiIdealTriangle c R a b hR ha hab hb

theorem area_projected_semiIdealTriangle_angle_defect
    (c R a b : ℝ) (hR : 0 < R) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi)
    (hinj : InjOn (OrbitSurface.projection Γ) (semiIdealTriangle c R a b)) :
    OrbitSurface.area Γ (OrbitSurface.projection Γ '' semiIdealTriangle c R a b) =
      ENNReal.ofReal (Real.pi - angle Complex.I (-deriv (circleCurve c R) b)
        - angle Complex.I (deriv (circleCurve c R) a)) := by
  rw [OrbitSurface.area_image Γ (isOpen_semiIdealTriangle c R a b).measurableSet hinj]
  exact volume_semiIdealTriangle_derivative_angle_defect c R a b hR ha hab hb

theorem area_projected_idealTriangle (c R : ℝ) (hR : 0 < R)
    (hinj : InjOn (OrbitSurface.projection Γ) (semiIdealTriangle c R 0 Real.pi)) :
    OrbitSurface.area Γ (OrbitSurface.projection Γ '' semiIdealTriangle c R 0 Real.pi) =
      ENNReal.ofReal Real.pi := by
  simpa only [sub_zero] using area_projected_semiIdealTriangle Γ c R 0 Real.pi hR
    le_rfl Real.pi_pos.le le_rfl hinj

end WP.Geometry.HyperbolicGaussBonnet
