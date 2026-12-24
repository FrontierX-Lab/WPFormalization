import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedCuspPrimitive

/-! Choose the positive representative in the original conjugacy class. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local

namespace Physical.Holonomy.Goldman.Periods

open Physical.Liouville
local notation "SL₂" => SL(2, ℝ)

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open Function.Periodic
open scoped UpperHalfPlane Manifold

namespace Filling
open WP.Geometry.HyperbolicModel IsManifold


variable (Γ Δ : Subgroup SL₂) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
local notation "π₀" => OrbitSurface.projection Γ
local notation "π₁" => OrbitSurface.projection Δ


open Set Metric Developing
namespace CuspLoop


open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Local.WPSource WP.V5.GenuineChildCut


theorem positive_period (a : primitiveParabolics Δ) (c : ParabolicCuspClass Δ)
    (hc : Quotient.mk (parabolicCuspSetoid Δ) a = c)
    (hp : PositiveParabolicPSL (QuotientGroup.mk (a.val : SL₂))) :
    ∃ T : SL₂, (∀ w : ℍ, π₁ (T • w) = π₁ (cuspClassFrame Δ c • w)) ∧
      ∀ w : ℍ, T • (|cuspClassShift Δ c| +ᵥ w) = (a.val : SL₂) • T • w := by
  let b := cuspClassPrimitive Δ c
  let q := cuspClassShift Δ c
  let P := cuspClassFrame Δ c
  have h₀ : Quotient.mk (parabolicCuspSetoid Δ) a = Quotient.mk (parabolicCuspSetoid Δ) b :=
    hc.trans (Quotient.out_eq c).symm
  obtain ⟨d,hd⟩ := (parabolicCuspClass_eq_iff Δ a b).mp h₀
  obtain ⟨Q,hQ⟩ := positiveParabolicPSL_unit_frame (a.val : SL₂) hp
  have hP := cuspClassFrame_form Δ c
  refine ⟨(d : SL₂)⁻¹ * P,fun w => ?_,fun w => ?_⟩
  · rw [mul_smul]
    exact OrbitSurface.projection_smul Δ d⁻¹ _
  rw [mul_smul,mul_smul,inv_smul_eq_iff,← mul_smul,← mul_smul]
  rcases hd with hd | hd
  · have h : (b.val : SL₂) = d.val * (a.val : SL₂) * d.val⁻¹ :=
      congrArg Subtype.val hd
    have he := signed_parabolic_frames_conjugate_same_sign Q P _ _ d 1 q one_ne_zero hQ hP h
    rw [one_mul] at he
    rw [← h,abs_of_pos he]
    symm
    simpa using framed_parabolic_zpow P b.val q hP 1 w
  have h : (b.val : SL₂)⁻¹ = d.val * (a.val : SL₂) * d.val⁻¹ := by
    rw [hd,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_inv]
    group
  have hP' := signed_parabolic_frame_inverse P b.val q hP
  have he := signed_parabolic_frames_conjugate_same_sign Q P _ _ d 1 (-q) one_ne_zero hQ hP' h
  rw [one_mul,neg_pos] at he
  rw [← h,abs_of_neg he]
  symm
  simpa using framed_parabolic_zpow P (b.val : SL₂)⁻¹ (-q) hP' 1 w

end CuspLoop
end Filling
end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
