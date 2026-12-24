import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.SaddleCoordinates
import Papers.WP.Proof.HigherOrder.V5CriticalUnitBigO

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.CuspEndpoint
open Set Filter Analysis HigherOrder.V5
open scoped Topology

lemma critical_Psi_epsilon_tendsto :
    Tendsto (fun x : ℝ => Psi x * (1 - x / xCritical))
      (𝓝[<] xCritical) (𝓝 (5/4 : ℝ)) := by
  obtain ⟨ε,hε,F,hF,hF0,he⟩ := Psi_critical_first_analytic_factor
  have ht := hF.continuousAt.tendsto.comp critical_sqrt_tendsto_zero
  rw [hF0] at ht
  apply ht.congr'
  have hpull := critical_unit_pullback Psi F 1 ε hε (by simpa only [Nat.reduceMul] using he)
  filter_upwards [hpull] with x hx
  simpa only [pow_one,Function.comp_def] using hx.2.symm

lemma parent_epsilon_scale_tendsto (gs ns : ℕ → ℕ) (xs : ℕ → ℝ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop)
    (hx : ∀ᶠ j in atTop, xs j ∈ Ioo (0 : ℝ) xCritical ∧
      (2 * (gs j : ℝ) - 1) * Psi (xs j) = (ns j : ℝ) - 1) :
    Tendsto (fun j => (1 - xs j / xCritical) / (5 * (gs j : ℝ) / (2 * (ns j : ℝ))))
      atTop (𝓝 1) := by
  have hn := cusp_count_tendsto gs ns hg hd
  have hP := critical_Psi_epsilon_tendsto.comp (parent_saddle_tendsto gs ns xs hg hd hx)
  have ht := ((hP.div_const (5/4 : ℝ)).mul (genus_correction_tendsto gs hg)).mul
    (cusp_correction_tendsto ns hn)
  norm_num only [div_self (by norm_num : (5/4 : ℝ) ≠ 0),one_mul] at ht
  apply ht.congr'
  filter_upwards [hx,hg.eventually (eventually_ge_atTop 1),hn.eventually (eventually_ge_atTop 2)]
    with j hj hgj hnj
  have hgr : (1 : ℝ) ≤ gs j := by exact_mod_cast hgj
  have hgp : (0 : ℝ) < gs j := by linarith
  have hnp : (0 : ℝ) < ns j := by linarith
  have hnm : (ns j : ℝ) - 1 ≠ 0 := by linarith
  have hgm : 2 * (gs j : ℝ) - 1 ≠ 0 := by linarith
  have he : Psi (xs j) = ((ns j : ℝ) - 1) / (2 * (gs j : ℝ) - 1) := by
    apply (eq_div_iff hgm).mpr
    nlinarith [hj.2]
  dsimp only [Function.comp_def]
  rw [he]
  field_simp
  ring

end WP.V5.Stage1.CuspEndpoint
