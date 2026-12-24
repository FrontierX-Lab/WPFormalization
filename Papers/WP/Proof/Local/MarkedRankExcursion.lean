import Papers.WP.Proof.Local.MarkedRankLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeJointLimit

/-! Identify the limiting Gaussian kernel on the unit excursion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open OrdinarySpatialCylinder
open WP.V5.Brownian.MeasuredReroot
open WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
open WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

theorem intervalMin_smul (x y : I) (f : C(I, ℝ)) {a : ℝ} (ha : 0 ≤ a) :
    intervalMin x y (a • f) = a * intervalMin x y f := by
  obtain ⟨u,hu,he,h⟩ := min_point x y f
  obtain ⟨v,hv,he',h'⟩ := min_point x y (a • f)
  rw [he,he']
  exact le_antisymm (h' u hu) (mul_le_mul_of_nonneg_left (h v hv) ha)

def labelRatio := Real.sqrt (varianceRatio * originalBCContourHeightScale)

theorem labelRatio_sq : labelRatio ^ 2 = varianceRatio * originalBCContourHeightScale :=
  Real.sq_sqrt (mul_nonneg varianceRatio_nonneg originalBCContourHeightScale_pos.le)

variable {k : ℕ} (x : Fin k → I) (b : Fin k → ℝ)

theorem rank_half_cov (f : C(I, ℝ)) :
    pathQuad b x (arityScale • f) / 2 =
      halfCovariance x (fun j => b j * labelRatio) f := by
  have ha : 0 ≤ arityScale := Real.sqrt_nonneg _
  unfold pathQuad quadratic halfCovariance
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [intervalMin_smul _ _ _ ha,← mul_assoc originalOrdinaryPhysicalArityScale,
    originalOrdinaryPhysicalArityScale_mul_arityScale_eq_published]
  change _ = b i * labelRatio * (b j * labelRatio) * intervalMin (x i) (x j) f
  rw [show b i * labelRatio * (b j * labelRatio) = b i * b j * labelRatio ^ 2 by ring,
    labelRatio_sq]
  ring

theorem rank_gaussian_eq (f : C(I, ℝ)) :
    rankTarget b x (arityScale • f) = gaussianTest x (fun j => b j * labelRatio) f := by
  change (Real.exp (-(max 0 (pathQuad b x (arityScale • f)) / 2)) : ℂ) =
    (Real.exp (-max 0 (halfCovariance x (fun j => b j * labelRatio) f)) : ℂ)
  rw [← rank_half_cov,← max_div_div_right (by norm_num : (0 : ℝ) ≤ 2),zero_div]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
