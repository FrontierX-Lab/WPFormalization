import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBidirectionalSign
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableThin

/-! Uniformly bounded moves in a deep lifted cusp are all powers of the same primitive. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)


open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicDirichlet Axial Axial.Classification Axial.AxisClassification
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
variable {Γ Λ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]

open WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.OrdinaryFiniteAreaFG
local notation "o" => UpperHalfPlane.I

theorem deep_parabolic {a : Γ} (ha : a ∈ primitiveParabolics Γ)
    (B : ℝ) {z w : ℍ} (hw : dist z w ≤ B)
    (hz : z ∈ displacementRegion a (Real.arsinh (Real.sinh (1 / 4) / Real.exp B))) :
    w ∈ displacementRegion a (1 / 4) := by
  obtain ⟨P, q, _, hq⟩ := exists_nonzero_parabolic_frame Γ a ha
  have he : 0 < Real.sinh (1 / 4) := Real.sinh_pos_iff.mpr (by norm_num)
  have hr : 0 < Real.arsinh (Real.sinh (1 / 4) / Real.exp B) :=
    Real.arsinh_pos_iff.mpr (by positivity)
  rw [displacementRegion_horoball _ _ _ _ hr hq] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [displacementRegion_horoball _ _ _ _ (by norm_num) hq]
  let y : ℍ := P⁻¹ • w
  have hy : P • y = w := smul_inv_smul P w
  refine ⟨y, ?_, hy⟩
  have hd : dist x y ≤ B := by
    rw [← (isometry_smul ℍ P).dist_eq x y, hy]
    exact hw
  change |q| / (2 * Real.sinh _) < x.im at hx
  rw [Real.sinh_arsinh, ← mul_div_assoc, div_div_eq_mul_div] at hx
  change |q| / (2 * Real.sinh (1 / 4)) < y.im
  have hxy := (UpperHalfPlane.im_le_im_mul_exp_dist x y).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) y.im_pos.le)
  rw [← mul_lt_mul_iff_left₀ (Real.exp_pos B), div_mul_eq_mul_div]
  exact hx.trans_le hxy

theorem deep_powers {a : Γ} (ha : a ∈ primitiveParabolics Γ)
    {B : ℝ} {z : ℍ}
    (hz : z ∈ displacementRegion a (Real.arsinh (Real.sinh (1 / 4) / Real.exp B)))
    (b : Γ) (hb : dist z ((b : SL₂) • z) ≤ B) : ∃ k : ℤ, b = a ^ k :=
  parabolic_identification_is_power Γ a ha.1 ha.2.1 ha.2.2 _ le_rfl b z
    (deep_parabolic ha B (by simpa only [dist_self] using (dist_nonneg.trans hb)) hz)
    (deep_parabolic ha B hb hz)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
