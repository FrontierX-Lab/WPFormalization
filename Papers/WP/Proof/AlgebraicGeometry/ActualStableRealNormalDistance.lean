import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalTriplet

/-! Normal rays realize the distance to a cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods

private theorem radius_sq (s t : ℝ) :
    (fermiPoint t s).re ^ 2 + (fermiPoint t s).im ^ 2 = Real.exp s ^ 2 := by
  change (Real.exp s * Real.sinh t / Real.cosh t) ^ 2 +
    (Real.exp s / Real.cosh t) ^ 2 = _
  field_simp
  nlinarith [Real.cosh_sq_sub_sinh_sq t]

private theorem ray_cosh (s t u v : ℝ) :
    Real.cosh (dist (ray o ho i s t) (ray o ho i u v)) =
      (Real.exp s ^ 2 + Real.exp u ^ 2 - 2 * (fermiPoint t s).re * (fermiPoint v u).re) /
      (2 * (fermiPoint t s).im * (fermiPoint v u).im) := by
  rw [ray, ray, (isometry_smul ℍ _).dist_eq, UpperHalfPlane.cosh_dist']
  congr 1
  rw [← radius_sq s t, ← radius_sq u v]
  ring

theorem ray_dist (s t v : ℝ) (h : t ≤ v) :
    dist (ray o ho i s t) (ray o ho i s v) = v - t := by
  apply Real.cosh_strictMonoOn.injOn dist_nonneg (sub_nonneg.mpr h)
  rw [ray_cosh, Real.cosh_sub]
  change (Real.exp s ^ 2 + Real.exp s ^ 2 -
      2 * (Real.exp s * Real.sinh t / Real.cosh t) * (Real.exp s * Real.sinh v / Real.cosh v)) /
    (2 * (Real.exp s / Real.cosh t) * (Real.exp s / Real.cosh v)) = _
  field_simp
  ring

theorem ray_nearest (s t u : ℝ) (h : 0 ≤ t) :
    t ≤ dist (ray o ho i u 0) (ray o ho i s t) := by
  apply (Real.cosh_strictMonoOn.le_iff_le h dist_nonneg).mp
  rw [ray_cosh]
  change Real.cosh t ≤ (Real.exp u ^ 2 + Real.exp s ^ 2 -
      2 * (Real.exp u * Real.sinh 0 / Real.cosh 0) * (fermiPoint t s).re) /
    (2 * (Real.exp u / Real.cosh 0) * (Real.exp s / Real.cosh t))
  rw [Real.sinh_zero, Real.cosh_zero, mul_zero, zero_div, mul_zero, zero_mul, sub_zero]
  field_simp
  nlinarith [sq_nonneg (Real.exp u - Real.exp s)]

theorem ray_covers (hv : GeodesicallyConvex U) (z : ℍ) (hz : z ∈ U) :
    ∃ s t : ℝ, 0 ≤ t ∧ ray o ho i s t = z := by
  let w := (wallFrame U o ho i)⁻¹ • z
  have h₀ : 0 ≤ w.re := wall_inside_nonneg U hv o ho i z hz
  refine ⟨(fermiCoordinates w).2, (fermiCoordinates w).1, ?_, ?_⟩
  · change 0 ≤ Real.arsinh (w.re / w.im)
    exact Real.arsinh_nonneg_iff.mpr (div_nonneg h₀ w.im_pos.le)
  rw [ray, fermiPoint_coordinates]
  exact smul_inv_smul _ _

end WP.Geometry.HyperbolicGaps.Normal
