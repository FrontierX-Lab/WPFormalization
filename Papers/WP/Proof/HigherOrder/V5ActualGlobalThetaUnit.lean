import Papers.WP.Proof.HigherOrder.V5ActualGaussianMorseFamily
import Papers.WP.Proof.Volumes.CriticalAmplitudeUnits

set_option maxHeartbeats 2400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

/-- The actual total kernel mass has one analytic unit continuation across
the full closed physical parameter interval, including the critical value1. -/
lemma actual_global_theta_unit :
    ∃ D : Set ℂ, IsOpen D ∧ Convex ℝ D ∧
      (∀ δ ∈ Icc (0:ℝ) y₀, (δ:ℂ) ∈ D) ∧ ∃ Q : ℂ → ℂ,
        AnalyticOnNhd ℂ Q D ∧ Q 0=1 ∧
        (∀ δ ∈ Icc (0:ℝ) y₀, Q (δ:ℂ)=(Theta (y₀-δ):ℂ)) ∧
        ∀ z ∈ D, 0 < (Q z).re := by
  obtain ⟨Ω,hΩ,_hΩconv,hcover,_R,Q₀,_Ahat,_hR,hQ,_hA,hmatch,_hmom,_hcoeff,_hunit,
    _hraw,_hR0,_hR'⟩ := common_holomorphic_kernel_moments
  let E : Set ℂ := {δ | (y₀:ℂ)-δ ∈ Ω}
  let Q : ℂ → ℂ := fun δ => Q₀ ((y₀:ℂ)-δ)
  have hE : IsOpen E := hΩ.preimage (continuous_const.sub continuous_id)
  have hcoverE (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) y₀) : (δ:ℂ) ∈ E := by
    change (y₀:ℂ)-(δ:ℂ) ∈ Ω
    rw [←Complex.ofReal_sub]
    exact hcover (y₀-δ) ⟨sub_nonneg.mpr hδ.2,sub_le_self _ hδ.1⟩
  have hQa : AnalyticOnNhd ℂ Q E := by
    intro δ hδ
    exact (hQ _ hδ).comp (analyticAt_const.sub analyticAt_id)
  have hphysical (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) y₀) : Q (δ:ℂ)=(Theta (y₀-δ):ℂ) := by
    dsimp only [Q]
    rw [←Complex.ofReal_sub,(hmatch (y₀-δ) ⟨sub_nonneg.mpr hδ.2,sub_le_self _ hδ.1⟩).1]
    rfl
  have hQ0 : Q 0=1 := by
    have hv := hphysical 0 ⟨le_rfl,y₀_pos.le⟩
    simpa only [Complex.ofReal_zero,sub_zero,Theta,total_weight_critical_value,Complex.ofReal_one] using hv
  let O : Set ℂ := interior {δ | δ ∈ E ∧ 0 < (Q δ).re}
  have hO : IsOpen O := isOpen_interior
  have hcoverO (δ : ℝ) (hδ : δ ∈ Icc (0:ℝ) y₀) : (δ:ℂ) ∈ O := by
    have hδE := hcoverE δ hδ
    have hpos : 0 < (Q (δ:ℂ)).re := by
      rw [hphysical δ hδ,Complex.ofReal_re]
      exact marked_Theta_pos _ ⟨sub_nonneg.mpr hδ.2,sub_le_self _ hδ.1⟩
    have he : ∀ᶠ z : ℂ in 𝓝 (δ:ℂ), 0 < (Q z).re :=
      (Complex.continuous_re.continuousAt.comp (hQa _ hδE).continuousAt).tendsto.eventually
        (eventually_gt_nhds hpos)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hE.mem_nhds hδE,he] with z hz hp
    exact ⟨hz,hp⟩
  obtain ⟨D,hD,hconv,hcoverD,hDO⟩ := gaussian_convex_segment_neighborhood 0 y₀ O hO hcoverO
  have hDE (z : ℂ) (hz : z ∈ D) : z ∈ E :=
    ((interior_subset : interior {δ | δ ∈ E ∧ 0 < (Q δ).re} ⊆ {δ | δ ∈ E ∧ 0 < (Q δ).re}) (hDO hz)).1
  refine ⟨D,hD,hconv,hcoverD,Q,hQa.mono hDE,hQ0,hphysical,?_⟩
  intro z hz
  exact ((interior_subset : interior {δ | δ ∈ E ∧ 0 < (Q δ).re} ⊆ {δ | δ ∈ E ∧ 0 < (Q δ).re}) (hDO hz)).2

end WP.HigherOrder.V5
