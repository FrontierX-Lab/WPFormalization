import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCircleFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeStripMass

/-! Differential of a local unit phase with the exact sign of the collision gauge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)



open ComplexEtale Physical Physical.Weak WP.Geometry.Cohomology
variable {d : ℕ}
local notation "V" => RealModel d
variable {z f : RealModel d → ℂ} {B : RealModel d → ℝ} {x : RealModel d}

theorem phase_value (hz : ContinuousAt z x) (hn : z x ≠ 0)
    (hB : ContinuousAt B x) :
    ContinuousAt (fun y => readPhase (z x) (z y) (B y)) x := by
  have ht := (hz.const_mul (z x)⁻¹).clog (by
    rw [inv_mul_cancel₀ hn]
    exact Complex.one_mem_slitPlane)
  exact ((Complex.continuous_im.continuousAt.comp
    (ht.add continuousAt_const)).div_const _).add hB

theorem small_character {Y : Type*} [TopologicalSpace Y] {y : Y} {a : Y → ℝ}
    (ha : ContinuousAt a y) (h₀ : a y = 0)
    (he : ∀ᶠ p in 𝓝 y, Complex.exp ((a p : ℂ) * Ω) = 1) : ∀ᶠ p in 𝓝 y, a p = 0 := by
  have hc := (Complex.continuous_ofReal.continuousAt.comp ha).mul (continuousAt_const (y := Ω))
  filter_upwards [phase_log hc (by simp [h₀]),he] with p hp he'
  change Complex.log (Complex.exp ((a p : ℂ) * Ω)) = _ at hp
  rw [he',Complex.log_one] at hp
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hp.symm).resolve_right (by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero))

theorem shift_germ (hz : ContinuousAt z x) (hn : z x ≠ 0) (hB : ContinuousAt B x)
    {c : ℝ → V} (hc : ContinuousAt c 0) (h₀ : c 0 = x)
    (ht : ∀ᶠ t in 𝓝 (0 : ℝ), unitPhase (z (c t)) (B (c t)) =
      unitPhase (z x) (B x) * Complex.exp ((t : ℂ) * Ω)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), readPhase (z x) (z (c t)) (B (c t)) =
      readPhase (z x) (z x) (B x) + t := by
  have h : Tendsto c (𝓝 0) (𝓝 x) := h₀ ▸ hc.tendsto
  let r : V → ℝ := fun y => readPhase (z x) (z y) (B y)
  have hr : ContinuousAt (r ∘ c) 0 := by
    rw [ContinuousAt,comp_apply,h₀]
    exact (show ContinuousAt r x from phase_value hz hn hB).tendsto.comp h
  apply (small_character (hr.sub (continuousAt_const (y := r x) |>.add continuousAt_id))
    (by simp [h₀]) ?_).mono
  · exact fun _ hy => sub_eq_zero.mp hy
  filter_upwards [ht,h.eventually (hz.eventually_ne hn)] with t he hn'
  rw [read_character hn hn',read_character hn hn] at he
  change Complex.exp (((r (c t) - (r x + t) : ℝ) : ℂ) * Ω) = 1
  simp only [Complex.ofReal_sub,Complex.ofReal_add,sub_mul,
    add_mul,Complex.exp_sub,Complex.exp_add]
  rw [div_eq_iff (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)),one_mul]
  exact he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
