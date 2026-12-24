import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortRigidity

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



theorem spacing {c d s : ℝ} (hc : 4 < c) (hc' : c ≤ 81 / 20) (hd : 4 < d) (hd' : d ≤ 81 / 20)
    (hs : 0 < s) (hs' : s ≤ 1 / 2) (ht : 2 ≤ |2 - c * d * s ^ 2|) :
    |c * d * s - c - d| < 1 := by
  have h : 4 ≤ c*d*s^2 := by
    have hp : 0 < c*d*s^2 := by positivity
    rcases le_abs.mp ht with he|he <;> linarith
  have hp : 0 < c*d := by positivity
  have hq : c*d ≤ (81 / 20)*(81 / 20) :=
    mul_le_mul hc' hd' (by linarith) (by norm_num)
  have hl : 8 ≤ c*d*s := by
    nlinarith only [h,mul_nonneg (mul_pos hp hs).le (sub_nonneg.mpr hs')]
  have hu := mul_le_mul hq hs' hs.le (by norm_num)
  rw [abs_lt]
  constructor <;> linarith

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem ordered {c x e y : ℝ} (ha : Reads P a (unipotent 1)) (h : a ∈ primitiveParabolics Γ)
    (hb : Reads P b (slide c x)) (hc : 4 < c) (hc' : c ≤ 81 / 20)
    (hd : Reads P d (slide e y)) (he : 4 < e) (he' : e ≤ 81 / 20)
    (hs : x ≤ y) (hs' : y - x ≤ 1 / 2) : d = b := by
  have h₀ := (slide_entries e y).2
  rcases hs.eq_or_lt with rfl|hv
  · apply ha.rigid h hb (by rwa [abs_of_pos (by linarith : 0 < c)]) hd h₀
    rw [slide_back,(slide_cross _ _ _ _).2,sub_self,mul_zero,zero_sub,neg_neg,abs_lt]
    constructor <;> linarith
  have ht : 2 ≤ |tau (slide c x * slide e y)| := by
    rw [(hb.mul hd).trace]
    exact FreeLoops.abs_trace_ge_two Γ (b*d)
  rw [(slide_cross _ _ _ _).1] at ht
  have hv' := spacing hc hc' he he' (sub_pos.mpr hv) hs' ht
  have hu : d = b⁻¹ := by
    apply ha.rigid h hb.reverse (by rw [abs_neg,abs_of_pos (by linarith : 0 < c)]; exact hc)
      hd h₀
    rw [slide_back,neg_neg,(slide_cross _ _ _ _).2]
    exact hv'
  rw [hu] at hd
  have hh : same (slide (-c) x) (slide e y) :=
    same.trans (same.symm hb.reverse) hd
  rcases hh with h'|h'
  · have hh' := (slide_entries (-c) x).1
    rw [h',(slide_entries e y).1] at hh'
    linarith
  have hh' := (slide_entries (-c) x).2
  rw [h',tau_neg,h₀] at hh'
  norm_num at hh'

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
