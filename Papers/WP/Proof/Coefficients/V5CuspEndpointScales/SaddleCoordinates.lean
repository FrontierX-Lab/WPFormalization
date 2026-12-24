import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.Arithmetic
import Papers.WP.Proof.Analysis.ChainParameterProfile
import Papers.WP.Proof.Analysis.ParameterInverse

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.CuspEndpoint
open Set Filter Analysis
open scoped Topology

lemma parent_coordinate_tendsto (gs ns : ℕ → ℕ) (xs : ℕ → ℝ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop)
    (hx : ∀ᶠ j in atTop, xs j ∈ Ioo (0 : ℝ) xCritical ∧
      (2 * (gs j : ℝ) - 1) * Psi (xs j) = (ns j : ℝ) - 1) :
    Tendsto (fun j => inverseY (xs j)) atTop (𝓝[<] y₀) := by
  have ht := densityY_tendsto_critical.comp (modified_density_tendsto gs ns hg hd)
  apply ht.congr'
  filter_upwards [hx,hg.eventually (eventually_ge_atTop 1)] with j hj hgj
  have hgr : (1 : ℝ) ≤ gs j := by exact_mod_cast hgj
  have hden : 0 < 2 * (gs j : ℝ) - 1 := by linarith
  have hY := (inverseY_branch (xs j) ⟨hj.1.1.le,hj.1.2⟩).1
  have he : density (inverseY (xs j)) = 2 * ((ns j : ℝ) - 1) / (2 * (gs j : ℝ) - 1) := by
    apply (eq_div_iff hden.ne').mpr
    have hs := hj.2
    change (2 * (gs j : ℝ) - 1) * (density (inverseY (xs j)) / 2) = (ns j : ℝ) - 1 at hs
    nlinarith
  dsimp only [Function.comp_def]
  rw [← he,chain_densityY_density _ hY]

lemma parent_saddle_tendsto (gs ns : ℕ → ℕ) (xs : ℕ → ℝ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop)
    (hx : ∀ᶠ j in atTop, xs j ∈ Ioo (0 : ℝ) xCritical ∧
      (2 * (gs j : ℝ) - 1) * Psi (xs j) = (ns j : ℝ) - 1) :
    Tendsto xs atTop (𝓝[<] xCritical) := by
  have hY := parent_coordinate_tendsto gs ns xs hg hd hx
  have ht := XR_continuous.continuousAt.tendsto.comp (hY.mono_right nhdsWithin_le_nhds)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨ht.congr' ?_,hx.mono (fun _ h => h.1.2)⟩
  filter_upwards [hx] with j hj
  exact (inverseY_branch (xs j) ⟨hj.1.1.le,hj.1.2⟩).2

end WP.V5.Stage1.CuspEndpoint
