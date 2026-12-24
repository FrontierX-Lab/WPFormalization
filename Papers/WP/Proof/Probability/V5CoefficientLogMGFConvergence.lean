import Papers.WP.Proof.HigherOrder.V5ActualRealMGFError
import Papers.WP.Proof.Probability.V5CoefficientCharacteristicConvergence

/-! The complete quantitative QL2 estimate gives the original log-MGF limit
on every source sequence, retaining the literal moment formula. -/
noncomputable section
namespace WP.V5.Stage1.CoefficientCLT
open WP Set Filter
open scoped Topology

theorem actual_log_mgf_tendsto (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p)
    (gs : ℕ → ℕ) (xs : ℕ → ℝ) (hx : ∀ n, xs n ∈ Ioo (0:ℝ) xCritical)
    (hh : Tendsto (fun n => (complexity (gs n) p:ℝ)) atTop atTop)
    (hμ : Tendsto (fun n => (complexity (gs n) p:ℝ)*Psi (xs n)) atTop atTop) (u : ℝ) :
    Tendsto (fun n => Real.log (momentSeries P (gs n) p (xs n)
      ((complexity (gs n) p:ℝ)*Psi (xs n))
      (Real.sqrt ((complexity (gs n) p:ℝ)*euler Psi (xs n))) u)) atTop (𝓝 (u^2/2)) := by
  obtain ⟨c,C,M₀,hc,_,_,hbound⟩ := real_mgf_error_proved P p hp
  let M : ℕ → ℝ := fun n => min (complexity (gs n) p:ℝ)
    ((complexity (gs n) p:ℝ)*Psi (xs n))
  have hM : Tendsto M atTop atTop := minimum_scale_tendsto gs xs p hh hμ
  have hroot : Tendsto (fun n => Real.sqrt (M n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hM
  have hwindow : ∀ᶠ n in atTop, |u| ≤ c*Real.sqrt (M n) :=
    (hroot.const_mul_atTop hc).eventually (eventually_ge_atTop |u|)
  have he : Tendsto (fun n => C/Real.sqrt (M n)*(|u|+|u|^3)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hroot.const_div_atTop C).mul_const (|u|+|u|^3)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) _ he
  filter_upwards [hh.eventually (eventually_gt_atTop (0:ℝ)),
    hM.eventually (eventually_ge_atTop M₀),hwindow] with n hn hMn hwin
  have hN : 0 < complexity (gs n) p := by exact_mod_cast hn
  have hs : Stable (gs n) p := by unfold Stable complexity at *; omega
  simpa only [Real.norm_eq_abs] using (hbound (gs n) hs (xs n) (hx n) hMn u hwin).2

end WP.V5.Stage1.CoefficientCLT
