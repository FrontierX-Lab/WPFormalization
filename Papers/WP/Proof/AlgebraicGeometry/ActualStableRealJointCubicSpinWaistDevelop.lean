import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistDeck

/-! Holomorphic coordinates and a uniform transverse radius about an arbitrary axial frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Topology UpperHalfPlane MatrixGroups Manifold ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path

open WP.Geometry.HyperbolicModel Axial

local notation "SL₂" => SL(2, ℝ)
local notation "i₀" => UpperHalfPlane.I

def waistAxis (A : SL₂) (w : ℂ) : ℍ := A • UpperHalfPlane.ofComplex (waistExp w)

def waistDevelop (A : SL₂) (w : ℂ) : ℂ := waistAxis A w

theorem waist_exp_diagonal {w : ℂ} (hw : 0 < (waistExp w).im) (r : ℝ) :
    UpperHalfPlane.ofComplex (waistExp (w + r)) =
      diagonal r • UpperHalfPlane.ofComplex (waistExp w) := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (waist_exp_pos hw _),diagonal_smul,
    UpperHalfPlane.coe_pos_real_smul,Complex.real_smul,
    UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  exact waist_exp_add w r

theorem waist_exp_control {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ w : ℂ, |w.im| < ρ →
      0 < (waistExp w).im ∧ ‖waistExp w‖ ≤ 2 * (waistExp w).im ∧
      dist (UpperHalfPlane.ofComplex (waistExp w)) (axis w.re) < ε := by
  let f := fun r : ℝ => waistExp (r * Complex.I)
  have hf : Continuous f := by unfold f waistExp; fun_prop
  have he : f 0 = Complex.I := by simp [f,waistExp]
  have hz : 0 < (f 0).im := by simp [he]
  have ho : ContinuousAt UpperHalfPlane.ofComplex (f 0) :=
    (show ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω UpperHalfPlane.ofComplex (f 0) from
      UpperHalfPlane.contMDiffAt_ofComplex hz).continuousAt
  have ha : UpperHalfPlane.ofComplex (f 0) = i₀ := by
    rw [he]; exact UpperHalfPlane.ofComplex_apply i₀
  have ht : ∀ᶠ r in 𝓝 (0 : ℝ),
      0 < (f r).im ∧ ‖f r‖ < 2 * (f r).im ∧ dist (UpperHalfPlane.ofComplex (f r)) i₀ < ε := by
    have hp := Complex.continuous_im.comp hf
    have hd := (ho.comp hf.continuousAt).dist (continuousAt_const (y := i₀))
    have ht : Continuous (fun r => 2 * (f r).im - ‖f r‖) := (continuous_const.mul hp).sub hf.norm
    have hq : 0 < 2 * (f 0).im - ‖f 0‖ := by norm_num [he]
    filter_upwards [hp.continuousAt.eventually (lt_mem_nhds hz),
      ht.continuousAt.eventually (lt_mem_nhds hq),
      hd.eventually (gt_mem_nhds (show dist (UpperHalfPlane.ofComplex (f 0)) i₀ < ε by
        rwa [ha,dist_self]))] with r h₁ h₂ h₃
    exact ⟨h₁,sub_pos.mp h₂,h₃⟩
  obtain ⟨ρ,hρ,h⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨ρ,hρ,fun w hw => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := h (y := w.im) (by simpa [Real.dist_eq] using hw)
  have h₀ : i₀ = axis 0 := by apply UpperHalfPlane.ext_re_im <;> simp
  have hw' : w = (w.im : ℂ) * Complex.I + (w.re : ℂ) := by rw [add_comm]; simp
  have hδ : UpperHalfPlane.ofComplex (waistExp w) = diagonal w.re •
      UpperHalfPlane.ofComplex (f w.im) := by
    conv_lhs => rw [hw']
    exact waist_exp_diagonal h₁ w.re
  have he' : waistExp w = (Real.exp w.re : ℂ) * f w.im := by
    conv_lhs => rw [hw']
    exact waist_exp_add _ _
  have hp : (waistExp w).im = Real.exp w.re * (f w.im).im := by
    rw [he',Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
  refine ⟨hp.symm ▸ mul_pos (Real.exp_pos _) h₁,?_,?_⟩
  · rw [hp,he',norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left h₂.le (Real.exp_pos _).le
  rw [hδ,show axis w.re = diagonal w.re • i₀ by rw [h₀,diagonal_axis,zero_add],
    (isometry_smul ℍ (diagonal w.re)).dist_eq]
  exact h₃

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path
