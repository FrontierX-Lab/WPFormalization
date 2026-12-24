import Papers.WP.Proof.AlgebraicGeometry.ActualCrossingProductBounds
import Papers.WP.Proof.AlgebraicGeometry.ActualCrossingSlowHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPoincarePatch

/-! The double logarithmic height has bounded derivative in each cusp coordinate. -/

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

def mask (s : Finset (Fin d)) : Fin d → Bool := fun i => decide (i ∈ s)

theorem selected {s : Finset (Fin d)} (j : Fin d) : mask s j = true ↔ j ∈ s :=
  decide_eq_true_iff

variable {s : Finset (Fin d)} {z : Model d}

theorem product_slot (h : z ∈ poly (mask s)) {j : Fin d} (hj : j ∈ s) :
    product s z ≤ Complex.normSq (z j) := by
  rw [Complex.normSq_eq_norm_sq,product,← Finset.mul_prod_erase _ _ hj]
  apply mul_le_of_le_one_right (by positivity)
  apply Finset.prod_le_one₀ (fun _ _ => sq_nonneg _)
  exact fun i _ => pow_le_one₀ (by positivity) (h i).2.le

theorem depth_control (h : z ∈ poly (mask s)) {t B : ℝ} (ht : 0 < t) (hB : 0 < B)
    (hb : t ≤ B * product s z) {j : Fin d} (hj : j ∈ s) :
    depth (Complex.normSq (z j)) ≤ (1 + |Real.log B|) * (1 + |Real.log t|) := by
  have hx := (h j).1 ((selected j).mpr hj)
  have H := Real.log_le_log ht (hb.trans
    (mul_le_mul_of_nonneg_left (product_slot h hj) hB.le))
  rw [Real.log_mul hB.ne' hx.1.ne'] at H
  unfold depth
  nlinarith [neg_le_abs (Real.log t),le_abs_self (Real.log B),
    mul_nonneg (abs_nonneg (Real.log B)) (abs_nonneg (Real.log t))]

theorem width_control (h : z ∈ poly (mask s)) {t B : ℝ} (ht : 0 < t) (hB : 0 < B)
    (hb : t ≤ B * product s z) (j : Fin d) :
    |if mask s j then width (z j) else 1| ≤
      (if j ∈ s then ‖z j‖ else 1) * ((1 + |Real.log B|) * (1 + |Real.log t|)) := by
  by_cases hj : j ∈ s
  · have e := (selected j).mpr hj
    rw [ite_eq_left e,ite_eq_left hj,abs_of_pos (width_pos ((h j).1 e))]
    exact mul_le_mul_of_nonneg_left (depth_control h ht hB hb hj) (norm_nonneg _)
  rw [ite_eq_right (mt (selected j).mp hj),ite_eq_right hj,abs_one,one_mul]
  exact one_le_mul_of_one_le_of_one_le (by simp) (by simp)

theorem derivative_slot {f : Model d → ℝ} (hr : LocallySmooth f) (h : DoubleZero s f)
    {B : ℝ} (hB : 0 < B) (hu : ∀ᶠ z in 𝓝 (0 : Model d), f z ≤ B * product s z)
    (j : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0 : Model d), z ∈ poly (mask s) →
      0 < f z → product s z ≤ f z →
      ‖deriv slow (f z)‖ * ‖part j f z‖ * |if mask s j then width (z j) else 1| ≤ C := by
  obtain ⟨A,hA,ha⟩ := h.weighted hr j
  refine ⟨4 * A * (1 + |Real.log B|),by positivity,?_⟩
  filter_upwards [hu,ha] with z hz hz' h₁ h₂ h₃
  let D := ‖deriv slow (f z)‖
  let R := 1 + |Real.log B|
  let r := 1 + |Real.log (f z)|
  have hd : 0 ≤ D := norm_nonneg _
  have hw : 0 ≤ R * r := by unfold R r; positivity
  apply (mul_le_mul_of_nonneg_left (width_control h₁ h₂ hB hz j) (by positivity)).trans
  have e : D * ‖part j f z‖ * ((if j ∈ s then ‖z j‖ else 1) * (R * r)) =
      D * (‖part j f z‖ * (if j ∈ s then ‖z j‖ else 1)) * (R * r) := by ring
  rw [e]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hz'.trans (mul_le_mul_of_nonneg_left h₃ hA)) hd) hw).trans
  rw [show D * (A * f z) * (R * r) = D * f z * r * A * R by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (slow_bound h₂) hA)
    (by positivity)

end Poincare
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
