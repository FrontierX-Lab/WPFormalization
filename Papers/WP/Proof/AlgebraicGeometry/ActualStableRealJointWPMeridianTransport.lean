import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianTurning

/-! Compactly supported changes of complex frame preserve the signed winding. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

open scoped unitInterval

variable {f g : Circle → ℂ} {hf : Continuous f} {hg : Continuous g}
  {hn : ∀ z, f z ≠ 0} {hm : ∀ z, g z ≠ 0}

theorem turn_scale (hf : Continuous f) (hn : ∀ z, f z ≠ 0)
    {a : ℂ} (ha : a ≠ 0) :
    turn (fun z => f z * a) (hf.mul continuous_const) (fun z => mul_ne_zero (hn z) ha) =
      turn f hf hn := by
  have hh : turn (fun _ : Circle => a) continuous_const (fun _ => ha) = 0 :=
    winding_normalizedLoop_const (phase a ha)
  rw [turn_mul hf hn continuous_const (fun _ => ha), hh, add_zero]

theorem turn_near (h : ∀ z, ‖g z - f z‖ < ‖f z‖) :
    turn f hf hn = turn g hg hm := by
  let F (p : I × Circle) := f p.2 + (p.1:ℝ) • (g p.2 - f p.2)
  apply turn_homotopy F (by dsimp only [F]; fun_prop) _ (by simp [F]) (by simp [F])
  intro p he
  have ht : ‖(p.1:ℝ) • (g p.2 - f p.2)‖ < ‖f p.2‖ := by
    rw [norm_smul,Real.norm_of_nonneg p.1.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2) (h _)
  dsimp only [F] at he
  rw [eq_neg_of_add_eq_zero_right he, norm_neg] at ht
  exact ht.false

theorem turn_frame (H : ℂ ≃ₜ ℂ) {K : Set ℂ} (hc : IsCompact K)
    (hh : EqOn H id Kᶜ) (p : ℂ)
    (fe : ∀ z, f z ≠ p) (hf : Continuous f) :
    turn (fun z => f z - p) (hf.sub continuous_const) (fun z => sub_ne_zero.mpr (fe z)) =
    turn (fun z => H (f z) - H p) ((H.continuous.comp hf).sub continuous_const)
      (fun z => sub_ne_zero.mpr (H.injective.ne (fe z))) := by
  obtain ⟨A,hA⟩ := hc.isBounded.exists_norm_le
  obtain ⟨B,hB⟩ := (isCompact_range hf).isBounded.exists_norm_le
  let R := |A| + |B| + ‖p‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have he (x : ℂ) (hx : ‖x‖ ≤ |B| + ‖p‖) : H (x + (R:ℂ)) = x + R := by
    apply hh
    intro h
    have h₁ := norm_sub_le (x + (R:ℂ)) x
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg hR.le] at h₁
    dsimp [R] at h₁
    have ha : ‖x + (R:ℂ)‖ ≤ A := hA _ h
    dsimp [R] at ha
    linarith [le_abs_self A]
  let F (u : I × Circle) := H (f u.2 + ((u.1:ℝ) * R : ℝ)) - H (p + ((u.1:ℝ) * R : ℝ))
  symm
  refine turn_homotopy F (by dsimp only [F]; fun_prop) ?_ (by simp [F]) ?_
  · exact fun u => sub_ne_zero.mpr (H.injective.ne fun h => fe _ (add_right_cancel h))
  · intro z
    have hz : ‖f z‖ ≤ |B| + ‖p‖ := by
      linarith [hB _ (mem_range_self z), le_abs_self B, norm_nonneg p]
    simp only [F, show ((1:I) : ℝ) = 1 from rfl,one_mul,he (f z) hz,
      he p (le_add_of_nonneg_left (abs_nonneg _)),add_sub_add_right_eq_sub]

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
