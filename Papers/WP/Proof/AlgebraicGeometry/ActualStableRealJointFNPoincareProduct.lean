import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPoincareDisk

/-! Product cusp coordinates and the normal-crossing frame on a polydisk. -/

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

theorem width_pos {z : ℂ} (h : z ∈ disk) : 0 < width z :=
  mul_pos (norm_pos_iff.mpr (Complex.normSq_pos.mp h.1)) (zero_lt_one.trans (depth_gt h))

theorem width_le {z : ℂ} (h : z ∈ disk) : width z ≤ 3 := by
  have hr₀ := norm_pos_iff.mpr (Complex.normSq_pos.mp h.1)
  have he : ‖z‖ ^ 2 < 1 := (Complex.normSq_eq_norm_sq z) ▸ h.2
  have hu := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hr₀)) hr₀.le
  rw [Real.log_inv,mul_sub,mul_inv_cancel₀ hr₀.ne'] at hu
  rw [width,depth,Complex.normSq_eq_norm_sq,Real.log_pow]
  norm_num
  nlinarith

def slot (b : Bool) (x : ℂ) := if b then radial x else x

def block (b : Bool) (x : ℂ) : ℂ →L[ℝ] ℂ :=
  (if b then width x else 1) • ContinuousLinearMap.id ℝ ℂ

theorem block_det {b : Bool} {x : ℂ} (hx : b = true → x ∈ disk) :
    (block b x).det * (fderiv ℝ (slot b) x).det = 1 := by
  change LinearMap.det ((if b then width x else 1) •
    (LinearMap.id : ℂ →ₗ[ℝ] ℂ)) * _ = _
  rw [LinearMap.det_smul,Complex.finrank_real_complex,LinearMap.det_id,mul_one]
  cases b
  · change (1 : ℝ) ^ 2 * (fderiv ℝ id x).det = _
    rw [fderiv_id]
    change (1 : ℝ) ^ 2 * LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ) = _
    rw [LinearMap.det_id,one_pow,mul_one]
  exact radial_det (hx rfl)

variable {d : ℕ} (b : Fin d → Bool)

def poly := {z : Model d | ∀ i, (b i = true → z i ∈ disk) ∧ ‖z i‖ < 1}

def compress (z : Model d) (i : Fin d) := slot (b i) (z i)

def diagonal (z : Model d) : Model d →L[ℝ] Model d :=
  ContinuousLinearMap.pi fun i => (block (b i) (z i)).comp (ContinuousLinearMap.proj i)

theorem diagonal_bound {z : Model d} (hz : z ∈ poly b) : ‖diagonal b z‖ ≤ 3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖(if b i then width (z i) else 1) • x i‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs]
  apply mul_le_mul _ (norm_le_pi_norm x i) (norm_nonneg _) (by norm_num)
  split
  · rename_i h
    rw [abs_of_pos (width_pos ((hz i).1 h))]
    exact width_le ((hz i).1 h)
  norm_num

theorem compress_injective : InjOn (compress b) (poly b) := by
  intro z hz w hw he
  funext i
  have h := congrFun he i
  simp only [compress,slot] at h
  by_cases h₁ : b i = true
  · rw [ite_eq_left h₁,ite_eq_left h₁] at h
    exact injective ((hz i).1 h₁) ((hw i).1 h₁) h
  rwa [ite_eq_right h₁,ite_eq_right h₁] at h

theorem compress_bound {z : Model d} (hz : z ∈ poly b) : ‖compress b z‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [compress,slot]
  split
  · rename_i h
    exact (norm_lt ((hz i).1 h)).le
  exact (hz i).2.le

theorem compress_deriv {z : Model d} (hz : z ∈ poly b) :
    HasFDerivAt (compress b)
      (ContinuousLinearMap.pi fun i =>
        (fderiv ℝ (slot (b i)) (z i)).comp (ContinuousLinearMap.proj i)) z := by
  rw [hasFDerivAt_pi]
  intro i
  have hd : DifferentiableAt ℝ (slot (b i)) (z i) := by
    by_cases h : b i = true
    · rw [h]
      exact (derivative ((hz i).1 h)).differentiableAt
    rw [Bool.eq_false_iff.mpr h]
    exact differentiableAt_id
  exact hd.hasFDerivAt.comp z (hasFDerivAt_apply i z)

theorem determinant {z : Model d} (hz : z ∈ poly b) :
    (diagonal b z).det * (fderiv ℝ (compress b) z).det = 1 := by
  rw [(compress_deriv b hz).fderiv,diagonal,ContinuousLinearMap.det_pi,
    ContinuousLinearMap.det_pi,← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => block_det (hz i).1

end Poincare
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
