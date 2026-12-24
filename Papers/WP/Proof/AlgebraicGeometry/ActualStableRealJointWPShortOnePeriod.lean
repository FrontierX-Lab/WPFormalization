import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortSpacing

/-! A short pair of punctures determines its orbit by the unit cusp period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit

open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.BorderedWP WP.V5.GenuineChildCut

local notation "M" => SL(2, ℝ)
variable {Γ : Subgroup SL(2, ℝ)} {a b d : Γ} {P A B : SL(2, ℝ)}



variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem one_period (ha : Reads P a (unipotent 1)) (h : a ∈ primitiveParabolics Γ)
    (hb : b ∈ primitiveParabolics Γ) (hd : d ∈ primitiveParabolics Γ)
    (h₁ : 2 < |Matrix.trace ((b * a : Γ) : M).val|)
    (h₂ : |Matrix.trace ((b * a : Γ) : M).val| ≤ 41 / 20)
    (h₃ : 2 < |Matrix.trace ((d * a : Γ) : M).val|)
    (h₄ : |Matrix.trace ((d * a : Γ) : M).val| ≤ 41 / 20) :
    ∃ v : Γ, v * a * v⁻¹ = a ∧ v * d * v⁻¹ = b := by
  obtain ⟨c,x,hc,hc',hx⟩ := ha.normal_form hb h₁ h₂
  obtain ⟨e,y,he,he',hy⟩ := ha.normal_form hd h₃ h₄
  let n := ⌊x-y+1/2⌋
  have hl : (n:ℝ) ≤ x-y+1/2 := Int.floor_le _
  have hu : x-y+1/2 < (n:ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨a^n,?_,?_⟩
  · rw [(Commute.self_zpow a n).symm.eq,mul_inv_cancel_right]
  rcases le_total x (y+n) with ht|ht
  · exact ordered ha h hx hc hc' (ha.shift hy n) he he' ht (by linarith)
  exact (ordered ha h (ha.shift hy n) he he' hx hc hc' ht (by linarith)).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
