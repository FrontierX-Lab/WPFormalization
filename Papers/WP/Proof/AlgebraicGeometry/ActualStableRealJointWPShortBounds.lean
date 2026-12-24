import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortMatrices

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

omit [IsCancelSMul Γ ℍ] in
theorem Reads.normal_form (ha : Reads P a (unipotent 1)) (hb : b ∈ primitiveParabolics Γ)
    (h : 2 < |Matrix.trace ((b * a : Γ) : M).val|)
    (k : |Matrix.trace ((b * a : Γ) : M).val| ≤ 41 / 20) :
    ∃ c x, 4 < c ∧ c ≤ 81 / 20 ∧ Reads P b (ShortExit.slide c x) := by
  have he : ∃ B : M, Reads P b B ∧ tau B = 2 := by
    let X := inFrame P b
    have hf : Reads P b X := Or.inl rfl
    have hx := hf.trace.trans hb.2.1
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp hx with ht|ht
    · exact ⟨X,hf,ht⟩
    exact ⟨-X,Or.inr (neg_neg _).symm,by rw [tau_neg,ht,neg_neg]⟩
  obtain ⟨B,hB,ht⟩ := he
  rw [← (hB.mul ha).trace] at h k
  have hh : tau (B * unipotent 1) = 2 + B 1 0 := by
    simp [unipotent,tau,Matrix.mul_apply,Fin.sum_univ_two]
    unfold tau at ht
    linarith
  rw [hh] at h k
  have hv : B 1 0 < -4 := by
    obtain he|he := ha.separated hB
    · simp [he] at h
    rcases le_abs.mp he with hl|hl <;>
      rcases lt_abs.mp h with hr|hr <;> linarith [(abs_le.mp k).2]
  obtain ⟨x,hx⟩ := as_slide ht (-(B 1 0)) (by linarith) (neg_neg _).symm
  exact ⟨_,x,by linarith,by linarith [(abs_le.mp k).1],hx ▸ hB⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem Reads.shift {c x : ℝ} (ha : Reads P a (unipotent 1))
    (hb : Reads P b (ShortExit.slide c x)) (n : ℤ) :
    Reads P (a^n * b * (a^n)⁻¹) (ShortExit.slide c (x+n)) := by
  have h := ((ha.power n).mul hb).mul (ha.power (-n))
  rwa [zpow_neg,Int.cast_neg,slide_translation] at h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
