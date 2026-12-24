import Papers.WP.Proof.RandomGeometry.GeneralPlanarDensitySaddle
import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarPrefactor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
namespace WP.V5.Stage1.LeadingLimit
open Set Filter WP.RandomGeometry

/-- Positive finite density and diverging genus PRODUCE diverging cusp
counts; this is not an additional sequence hypothesis. -/
theorem cusps_tendsto_of_positive_density (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam)) :
    Tendsto ns atTop atTop := by
  have hgr : Tendsto (fun j => (gs j : ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hg
  have hnR : Tendsto (fun j => (ns j : ℝ)) atTop atTop := by
    apply (hd.pos_mul_atTop hlam hgr).congr'
    filter_upwards [hg.eventually_ge_atTop 1] with j hj
    have hne : (gs j : ℝ)≠0 := by exact_mod_cast (show gs j≠0 by omega)
    exact div_mul_cancel₀ _ hne
  exact tendsto_natCast_atTop_iff.mp hnR

/-- Literal parent saddle tends to the ORIGINAL fixed-density x=X(Ylam)
along arbitrary genus/cusp sequences, not only genus-indexed n(g). -/
theorem actual_parent_tendsto_fixed_density (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun j => primitiveSaddleX (gs j) (ns j)) atTop (𝓝 (XR (densityY lam))) := by
  have hn := cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  have hgr : Tendsto (fun j => (gs j : ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hg
  have hs := (hd.sub (hgr.const_div_atTop 1)).mul (primitive_genus_scale_tendsto_one.comp hg)
  simp only [sub_zero,mul_one] at hs
  have hshift : Tendsto (fun j => 2*((ns j-1 : ℕ) : ℝ)/(2*(gs j : ℝ)-1)) atTop (𝓝 lam) := by
    apply hs.congr'
    filter_upwards [hg.eventually_ge_atTop 1,hn.eventually_ge_atTop 1] with j hgj hnj
    exact (primitive_density_shift_identity (gs j) (ns j) hgj hnj).symm
  have hY : Tendsto (fun j => densityY (2*((ns j-1 : ℕ) : ℝ)/(2*(gs j : ℝ)-1)))
      atTop (𝓝 (densityY lam)) := by
    apply (Analysis.chain_densityY_continuousOn lam hlam.le).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hshift,?_⟩)
    filter_upwards [hg.eventually_ge_atTop 1] with j hgj
    have hgjR : (1 : ℝ)≤gs j := by exact_mod_cast hgj
    change 0≤2*((ns j-1 : ℕ) : ℝ)/(2*(gs j : ℝ)-1)
    exact div_nonneg (by positivity) (by linarith)
  simpa only [primitiveSaddleX,Function.comp_def] using XR_continuous.continuousAt.tendsto.comp hY

theorem actual_densityY_tendsto_fixed_density (gs ns : ℕ → ℕ)
    (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun j => densityY ((ns j : ℝ)/(gs j : ℝ))) atTop (𝓝 (densityY lam)) := by
  apply (Analysis.chain_densityY_continuousOn lam hlam.le).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hd,?_⟩)
  exact Eventually.of_forall (fun j => by change 0≤(ns j : ℝ)/(gs j : ℝ);positivity)

/-- The source positive-density regime itself yields one actual parent
compact interval. No compact-membership or saddle-limit conclusion is
added to the fixed-density source hypotheses. -/
theorem actual_parent_eventual_compact (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam)) :
    ∃ a b : ℝ, 0<a ∧ b<xCritical ∧
      ∀ᶠ j in atTop, primitiveSaddleX (gs j) (ns j)∈Icc a b := by
  have hs := Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)
  have he : 2*(lam/2)=lam := by ring
  rw [he] at hs
  let x : ℝ := XR (densityY lam)
  have hx : x∈Ioo (0 : ℝ) xCritical := hs.1
  have ht := actual_parent_tendsto_fixed_density gs ns hg lam hlam hd
  refine ⟨x/2,(x+xCritical)/2,by dsimp only [x] at *;linarith [hx.1],by linarith [hx.2],?_⟩
  have hlo := (tendsto_order.mp ht).1 (x/2) (by linarith [hx.1])
  have hup := (tendsto_order.mp ht).2 ((x+xCritical)/2) (by linarith [hx.2])
  filter_upwards [hlo,hup] with j hjlo hjup
  exact ⟨hjlo.le,hjup.le⟩

end WP.V5.Stage1.LeadingLimit
