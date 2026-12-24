import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortBounds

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



theorem Reads.inverse (hb : Reads P b B) : Reads P b⁻¹ B⁻¹ := by
  have hm : inFrame P (b⁻¹ : Γ) = (inFrame P b)⁻¹ := by
    rw [Subgroup.coe_inv]
    unfold inFrame
    group
  rw [Reads,hm]
  exact same.inv hb

theorem Reads.reverse {c x : ℝ} (hb : Reads P b (slide c x)) : Reads P b⁻¹ (slide (-c) x) :=
  slide_back c x ▸ hb.inverse

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem Reads.rigid {c x : ℝ} (ha : Reads P a (unipotent 1)) (h : a ∈ primitiveParabolics Γ)
    (hb : Reads P b (slide c x)) (hc : 4 < |c|) (hd : Reads P d A) (ht : tau A = 2)
    (hs : |((slide c x)⁻¹ * A) 1 0| < 1) : d = b := by
  have hm := hb.inverse.mul hd
  have hu := (ha.separated hm).resolve_right (not_le.mpr hs)
  have hv : inFrame P ((b⁻¹ * d : Γ) : M) 1 0 = 0 := by
    rcases hm with he|he <;> rw [he] <;> simp only [Matrix.SpecialLinearGroup.coe_neg,
      Matrix.neg_apply,hu,neg_zero]
  obtain ⟨n,hn⟩ := upper_in_frame_is_power Γ P a (b⁻¹ * d) h ha hv
  have he : d = b * a^n := inv_mul_eq_iff_eq_mul.mp hn
  have hk := hd.trace
  rw [he,← (hb.mul (ha.power n)).trace,slide_times,ht,abs_of_pos (by norm_num : (0:ℝ)<2)] at hk
  by_cases ho : n = 0
  · simpa [ho] using he
  have hn' : (1:ℝ) ≤ |(n:ℝ)| := by
    exact_mod_cast Int.one_le_abs ho
  have hm' : 4 < |c*(n:ℝ)| := by
    rw [abs_mul]
    exact hc.trans_le (le_mul_of_one_le_right (abs_nonneg _) hn')
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 2)).mp hk.symm with hq|hq <;>
    rcases lt_abs.mp hm' with hq'|hq' <;> linarith

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
