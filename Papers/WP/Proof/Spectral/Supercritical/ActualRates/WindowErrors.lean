import Papers.WP.Proof.Statements.V5.DenseGeometry.Parameters
import Papers.WP.Proof.RandomGeometry.PrimitivePlanarScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The four quantitative small terms in the literal (17.6) count window. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.SupercriticalActualRates

open Filter WP.RandomGeometry WP.V5.DenseGeometry
open scoped _root_.Topology

private theorem log_add_two_pow_div_rpow_tendsto_zero (j : ℕ) (s : ℝ) (hs : 0 < s) :
    Tendsto (fun q : ℝ => Real.log (q + 2) ^ j / q ^ s) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (j : ℝ) hs).tendsto_div_nhds_zero
  simp only [Real.rpow_natCast] at h
  have hupper := h.const_mul (2 ^ j : ℝ)
  rw [mul_zero] at hupper
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with q hq
    exact div_nonneg (pow_nonneg (Real.log_nonneg (by linarith)) _) (Real.rpow_nonneg (by linarith) _)
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with q hq
    have hq₀ : 0 < q := by linarith
    have hlog : Real.log (q + 2) ≤ 2 * Real.log q := by
      calc
        _ ≤ Real.log (2 * q) := Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2 + Real.log q := Real.log_mul (by norm_num) hq₀.ne'
        _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hq]
    rw [← mul_div_assoc, ← mul_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog _)
      (Real.rpow_nonneg hq₀.le _)

/-- The four quantitative errors in the actual (17.6) cutoffs tend to zero.
The third and fourth use the source's uniform trace bound `K/(b*gamma)`
up to a fixed factor. All terms use the literal microscopic threshold. -/
theorem shrinking_window_cutoff_errors (a C t : ℝ) (ha : 0 < a) :
    Tendsto (fun q : ℝ =>
      let (δ,b,K,_,τ) := supercriticalCutoffs q C
      let γ := a * δ ^ 2 / Real.log (q + 2) ^ 2
      let Λ := t / Real.sqrt q
      let T := K / (b * γ)
      (Λ / γ, K * Λ / τ, K * T * Λ, τ * T)) atTop (𝓝 (0,0,0,0)) := by
  have h₁ := (log_add_two_pow_div_rpow_tendsto_zero 2 (3/10) (by norm_num)).const_mul (t / a)
  have h₂ := (log_add_two_pow_div_rpow_tendsto_zero 1 (1/20) (by norm_num)).const_mul (C * t)
  have h₃ := (log_add_two_pow_div_rpow_tendsto_zero 4 (1/4) (by norm_num)).const_mul (C ^ 2 * t / a)
  have h₄ := (log_add_two_pow_div_rpow_tendsto_zero 3 (1/5) (by norm_num)).const_mul (C / a)
  simp only [mul_zero, pow_one] at h₁ h₂ h₃ h₄
  apply (h₁.prodMk_nhds (h₂.prodMk_nhds (h₃.prodMk_nhds h₄))).congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with q hq
  let u := q ^ (1 / 20 : ℝ)
  let L := Real.log (q + 2)
  have hq₀ : 0 < q := by linarith
  have hu : 0 < u := Real.rpow_pos_of_pos hq₀ _
  have hL : 0 < L := Real.log_pos (by linarith)
  have hp (m : ℕ) : u ^ m = q ^ ((m : ℝ) / 20) := by
    rw [show u = q ^ (1/20 : ℝ) from rfl, ← Real.rpow_mul_natCast hq₀.le]
    congr 1
    ring
  have hδ : q ^ (-1 / 10 : ℝ) = (u ^ 2)⁻¹ := by
    rw [hp, ← Real.rpow_neg hq₀.le]
    congr 1
    norm_num
  have hb : q ^ (-1 / 20 : ℝ) = u⁻¹ := by
    dsimp [u]
    rw [← Real.rpow_neg hq₀.le]
    congr 1
    norm_num
  have hSqrt : Real.sqrt q = u ^ 10 := by rw [Real.sqrt_eq_rpow, hp]; congr 1; norm_num
  have h6 : q ^ (3 / 10 : ℝ) = u ^ 6 := by rw [hp]; congr 1; norm_num
  have h5 : q ^ (1 / 4 : ℝ) = u ^ 5 := by rw [hp]; congr 1; norm_num
  have h4 : q ^ (1 / 5 : ℝ) = u ^ 4 := by rw [hp]; congr 1; norm_num
  dsimp [supercriticalCutoffs]
  change ((t / a) * (L ^ 2 / q ^ (3 / 10 : ℝ)),
      (C * t) * (L / u), (C ^ 2 * t / a) * (L ^ 4 / q ^ (1 / 4 : ℝ)),
      (C / a) * (L ^ 3 / q ^ (1 / 5 : ℝ))) = _
  rw [hδ,hb,hSqrt,h6,h5,h4]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    field_simp [ha.ne', hu.ne', hL.ne'] <;> ring

/-- The microscopic comparison errors at the original bounded-density
proof's effective saddle, retaining the exact source cutoff coordinates. -/
theorem actual_shrinking_window_cutoff_errors (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (a C t : ℝ) (ha : 0 < a) :
    Tendsto (fun g : ℕ =>
      let Q := primitivePlanarEffectiveScale g (n g)
      let (δ,b,K,_,τ) := supercriticalCutoffs Q C
      let γ := a * δ ^ 2 / Real.log (Q + 2) ^ 2
      let Λ := t / Real.sqrt Q
      let T := K / (b * γ)
      (Λ / γ, K * Λ / τ, K * T * Λ, τ * T)) atTop (𝓝 (0,0,0,0)) :=
  (shrinking_window_cutoff_errors a C t ha).comp (primitive_planar_scale_tendsto_atTop n hn)

end WP.V5.Stage1.SupercriticalActualRates
