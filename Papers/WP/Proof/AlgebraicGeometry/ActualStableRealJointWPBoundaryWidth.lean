import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryTransfer
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNLeviInvariance
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreCompactCoefficients

/-! An extra logarithm shrinks the gradient in each Poincaré frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

namespace Poincare

variable {d : ℕ}
local notation "E" => RealModel d

open ComplexEtale.Crossing

open Pieces.Moving.FibreIntegral SmoothCurves
local notation "J" => SmoothCurves.rotation d

def slower (t : ℝ) := 2 + slow t

theorem slower_ge (t : ℝ) : 1 ≤ slower t := by
  have h : 0 ≤ slow t := Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  unfold slower
  linarith

theorem slower_pos (t : ℝ) : 0 < slower t := zero_lt_one.trans_le (slower_ge _)

def wide (z : ℂ) := width z * (1 + Real.log (depth (Complex.normSq z)))

theorem wide_pos {z : ℂ} (h : z ∈ disk) : 0 < wide z :=
  mul_pos (width_pos h) (add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg (depth_gt h).le))

theorem wide_bound {s : Finset (Fin d)} {z : Model d} (h : z ∈ poly (mask s))
    {t B : ℝ} (ht : 0 < t) (hB : 0 < B) (hb : t ≤ B * product s z)
    {j : Fin d} (hj : j ∈ s) :
    wide (z j) ≤ (1 + |Real.log B|) * slower t * width (z j) := by
  have hz := (h j).1 ((selected _).mpr hj)
  have he := Real.log_le_log (zero_lt_one.trans (depth_gt hz)) (depth_control h ht hB hb hj)
  rw [Real.log_mul (by positivity) (by positivity)] at he
  have hu : 1 + |Real.log t| ≤ 2 * (1 + Real.log t ^ 2) := by
    nlinarith [sq_nonneg (|Real.log t| - 1),sq_abs (Real.log t)]
  have hv := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by norm_num) (by positivity)] at hv
  have hk := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |Real.log B|)
  have hh := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
  unfold wide
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (width_pos hz).le
  have h₁ := mul_le_mul_of_nonneg_left (slower_ge t) (abs_nonneg (Real.log B))
  unfold slower slow at h₁ ⊢
  linarith only [he,hv,hk,hh,h₁]

def displaced (b : Bool) (z : ℂ) := z + if b then 0 else 1/2

theorem displaced_bound : ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 (0 : ℂ),
    displaced false z ∈ disk ∧ wide (displaced false z) ≤ K := by
  let f := displaced false
  have h : f 0 ∈ disk := by
    norm_num [disk,f,displaced,Complex.normSq_apply]
  have hc : ContinuousAt f 0 := continuousAt_id.add continuousAt_const
  have hh := Complex.continuous_normSq.continuousAt.comp hc
  have h' : ContinuousAt (depth ∘ Complex.normSq ∘ f) 0 :=
    continuousAt_const.sub (hh.log h.1.ne')
  have hv : ContinuousAt (wide ∘ f) 0 := (hc.norm.mul h').mul
    (continuousAt_const.add (h'.log (zero_lt_one.trans (depth_gt h)).ne'))
  refine ⟨wide (f 0)+1,add_pos (wide_pos h) one_pos,?_⟩
  filter_upwards [hh.eventually (lt_mem_nhds h.1),hh.eventually (gt_mem_nhds h.2),
    hv.eventually (gt_mem_nhds (lt_add_one (wide (f 0))))] with z h₁ h₂ h₃
  exact ⟨⟨h₁,h₂⟩,le_of_lt h₃⟩

end Poincare
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
