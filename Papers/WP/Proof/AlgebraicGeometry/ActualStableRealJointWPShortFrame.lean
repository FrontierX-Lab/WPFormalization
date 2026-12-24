import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalExitIntegral
import Papers.WP.Proof.Geometry.UnitCuspGeometry
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableDeck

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


def Reads (P : M) (a : Γ) (A : M) : Prop :=
  inFrame P (a : M) = A ∨ inFrame P (a : M) = -A

theorem Reads.mul (ha : Reads P a A) (hb : Reads P b B) : Reads P (a*b) (A*B) := by
  have he : inFrame P ((a*b : Γ) : M) = inFrame P a * inFrame P b := by
    rw [Subgroup.coe_mul]
    unfold inFrame
    group
  unfold Reads
  rw [he]
  rcases ha with h|h <;> rcases hb with k|k <;> simp [h,k]

theorem Reads.power (ha : Reads P a (unipotent 1)) (n : ℤ) :
    Reads P (a^n) (unipotent n) := by
  have he := signed_inFrame_zpow_in_cusp_frame P a 1 one_ne_zero ha n
  simpa only [Reads,Subgroup.coe_zpow,mul_one] using he

theorem Reads.trace (ha : Reads P a A) :
    |tau A| = |Matrix.trace (a : M).val| := by
  have he : Matrix.trace (inFrame P a).val = Matrix.trace (a : M).val := by
    simpa only [inFrame, inv_inv] using Axial.trace_conjugate (a : M) P⁻¹
  rw [← he,Matrix.trace_fin_two]
  change _ = |tau (inFrame P a)|
  rcases ha with ha|ha <;> simp only [ha,tau_neg,abs_neg]

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [IsCancelSMul Γ ℍ] in
theorem Reads.separated (ha : Reads P a (unipotent 1)) (hb : Reads P b B) :
    B 1 0 = 0 ∨ 1 ≤ |B 1 0| := by
  let : DiscreteTopology (conjugatedGroup Γ P) := conjugatedGroup_discrete Γ P
  have he := signed_unit_shimizu (conjugatedGroup Γ P) _ _
    (inFrame_mem Γ P a a.property) (inFrame_mem Γ P b b.property) ha
  rcases hb with hb|hb <;> simpa [hb] using he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
