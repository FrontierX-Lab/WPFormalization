import Papers.WP.Proof.HigherOrder.V5SourcePoissonExactNormalization
import Papers.WP.Proof.Analysis.ChainParameterProfile
import Papers.WP.Proof.Marked.LogGrowth

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

/-- The prescribed integer cusp lattice tends to the original parameter;
there is no interpolation of the actual genus or cusp index. -/
lemma actual_switching_lattice (p : ℕ) (νstar Hfinal Y : ℝ) (hν : 0 < νstar)
    (hY : Y ∈ Ioo (densityY νstar) (densityY (2*νstar))) :
    Tendsto (latticeParameter p Y) atTop (𝓝 Y) ∧
    ∀ᶠ g : ℕ in atTop,
      Stable g p ∧ Hfinal ≤ (complexity g p:ℝ) ∧ 1 ≤ latticeCuspIndex p Y g ∧
      latticeParameter p Y g ∈ Ioo (densityY νstar) (densityY (2*νstar)) ∧
      (complexity g p:ℝ)*Psi (XR (latticeParameter p Y g))=(latticeCuspIndex p Y g:ℝ) := by
  have hlo := densityY_spec νstar hν.le
  have hhi := densityY_spec (2*νstar) (by positivity)
  have hY0 : 0 < Y := lt_of_le_of_lt hlo.1.1 hY.1
  have hYy : Y < y₀ := hY.2.trans hhi.1.2
  have hd : 0 < density Y := by
    have ht := density_strictMonoOn ⟨le_rfl,y₀_pos⟩ ⟨hY0.le,hYy⟩ hY0
    simpa only [density_zero_value] using ht
  have hinv : inverseY (XR Y)=Y := inverseY_eq_of_root _ _ hYy.le rfl
  have hμ : 0 < Psi (XR Y) := by unfold Psi;rw [hinv];positivity
  have hscale := complexity_real_tendsto_atTop p
  have hratio : Tendsto (fun g:ℕ=>(latticeCuspIndex p Y g:ℝ)/(complexity g p:ℝ))
      atTop (𝓝 (Psi (XR Y))) := by
    simpa only [latticeCuspIndex,mul_comm,Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop hμ.le).comp hscale
  have hlim : Tendsto (latticeParameter p Y) atTop (𝓝 Y) := by
    have hc : ContinuousAt densityY (2*Psi (XR Y)) :=
      chain_densityY_continuousOn.continuousAt (Ici_mem_nhds (by positivity))
    have he : densityY (2*Psi (XR Y))=Y := by
      unfold Psi
      rw [hinv,show 2*(density Y/2)=density Y by ring,chain_densityY_density Y ⟨hY0.le,hYy⟩]
    have ht := hc.tendsto.comp (hratio.const_mul 2)
    rw [he] at ht
    convert ht using 1
    funext g
    simp only [latticeParameter]
    congr 1
    ring
  have hk : Tendsto (latticeCuspIndex p Y) atTop atTop := by
    change Tendsto (fun g:ℕ=>⌊(complexity g p:ℝ)*Psi (XR Y)⌋₊) atTop atTop
    simpa only [mul_comm,Function.comp_def] using
      (tendsto_nat_floor_atTop (α:=ℝ)).comp (hscale.const_mul_atTop hμ)
  refine ⟨hlim,?_⟩
  filter_upwards [eventually_ge_atTop 2,hscale.eventually (eventually_ge_atTop Hfinal),
    hscale.eventually (eventually_gt_atTop (0:ℝ)),hk.eventually (eventually_ge_atTop 1),
    hlim.eventually (isOpen_Ioo.mem_nhds hY)] with g hg hH hh hgk hmem
  refine ⟨by unfold Stable;omega,hH,hgk,hmem,?_⟩
  have hkp : 0 < (latticeCuspIndex p Y g:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hgk)
  have hroot := (physicalDensitySaddle_spec
    ((latticeCuspIndex p Y g:ℝ)/(complexity g p:ℝ)) (div_pos hkp hh)).2
  unfold latticeParameter
  rw [show 2*(latticeCuspIndex p Y g:ℝ)/(complexity g p:ℝ)=
    2*((latticeCuspIndex p Y g:ℝ)/(complexity g p:ℝ)) by ring,hroot]
  field_simp

end WP.HigherOrder.V5
