import Papers.WP.Proof.Critical.SupercriticalEndpointLargeRank.Scale

/-! The exact error in (Q.1) vanishes along dense sequences, uniformly for
the whole window of parameters bounded by the actual saddle deficit. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology

namespace WP.V5.EndpointCuts
open WP.Analysis WP.V5.DenseGeometry WP.V5.EndpointLargeRank

private theorem dense_epsilon_tendsto_zero_along (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop) :
    Tendsto (fun i => denseEpsilon (gs i) (ns i)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨M, _, hCutoff⟩ := endpoint_saddle_uniform_cutoff (xCritical / 2)
      ⟨half_pos critical_x_pos, by linarith [critical_x_pos]⟩
    filter_upwards [hg.eventually_ge_atTop 1, hd.eventually_ge_atTop M]
      with i hgi hdi
    have hx := (hCutoff (gs i) (ns i) hgi hdi).2.2
    exact ha.trans (sub_pos.mpr ((div_lt_one critical_x_pos).mpr hx))
  · intro b hb
    let x₀ := max (xCritical / 2) (xCritical * (1 - b))
    have h₀ : x₀ ∈ Ioo (0 : ℝ) xCritical := by
      dsimp only [x₀]
      exact ⟨(half_pos critical_x_pos).trans_le (le_max_left _ _),
        max_lt (by linarith [critical_x_pos])
          (mul_lt_of_lt_one_right critical_x_pos (by linarith))⟩
    obtain ⟨M, _, hCutoff⟩ := endpoint_saddle_uniform_cutoff x₀ h₀
    filter_upwards [hg.eventually_ge_atTop 1, hd.eventually_ge_atTop M]
      with i hgi hdi
    have hx := (hCutoff (gs i) (ns i) hgi hdi).2.1
    have hx' : xCritical * (1 - b) < WP.RandomGeometry.primitiveSaddleX (gs i) (ns i) :=
      (le_max_right _ _).trans_lt hx
    have h : 1 - b < WP.RandomGeometry.primitiveSaddleX (gs i) (ns i) / xCritical :=
      (lt_div_iff₀ critical_x_pos).mpr (by rwa [mul_comm])
    unfold denseEpsilon
    linarith

/-- The two explicit terms in (Q.1) tend to zero for every admissible
moving cutoff on every sequence with diverging genus and cusp density. -/
theorem endpoint_q1_rate_tendsto_zero (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (u : ℕ → ℝ)
    (hu : ∀ᶠ i in atTop, u i ∈ Ioc (0 : ℝ) (denseEpsilon (gs i) (ns i))) :
    Tendsto (fun i =>
      (u i) ^ 4 / denseEpsilon (gs i) (ns i) ^ 3 +
        (u i) ^ 2 / ((gs i : ℝ) * Real.rpow (denseEpsilon (gs i) (ns i)) (3 / 2 : ℝ)))
      atTop (𝓝 0) := by
  have hε := dense_epsilon_tendsto_zero_along gs ns hg hd
  have hg' : Tendsto (fun i => (gs i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hg
  have hInv : Tendsto (fun i => 1 / (gs i : ℝ)) atTop (𝓝 0) := hg'.const_div_atTop 1
  have hUpper := hε.add hInv
  rw [zero_add] at hUpper
  refine squeeze_zero' ?_ ?_ hUpper
  · filter_upwards [hu] with i hi
    have hεi := hi.1.trans_le hi.2
    exact add_nonneg (div_nonneg (pow_nonneg hi.1.le _) (pow_nonneg hεi.le _))
      (div_nonneg (pow_nonneg hi.1.le _) (mul_nonneg (by positivity)
        (Real.rpow_nonneg hεi.le _)))
  · filter_upwards [hu, hg.eventually_ge_atTop 1, hε.eventually (Iio_mem_nhds zero_lt_one)]
      with i hi hgi hεi
    let ε := denseEpsilon (gs i) (ns i)
    have hep : 0 < ε := hi.1.trans_le hi.2
    have hgpos : 0 < (gs i : ℝ) := by exact_mod_cast (show 0 < gs i by omega)
    have hrp := Real.rpow_pos_of_pos hep (3 / 2 : ℝ)
    have hfour : (u i) ^ 4 / ε ^ 3 ≤ ε := by
      apply (div_le_iff₀ (pow_pos hep 3)).mpr
      calc
        _ ≤ ε ^ 4 := pow_le_pow_left₀ hi.1.le hi.2 4
        _ = _ := by ring
    have hεPower : ε ^ 2 ≤ Real.rpow ε (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ε 2]
      exact Real.rpow_le_rpow_of_exponent_ge hep hεi.le (by norm_num)
    have hTwo : (u i) ^ 2 / ((gs i : ℝ) * Real.rpow ε (3 / 2 : ℝ)) ≤
        1 / (gs i : ℝ) := by
      calc
        _ ≤ Real.rpow ε (3 / 2 : ℝ) / ((gs i : ℝ) * Real.rpow ε (3 / 2 : ℝ)) :=
          div_le_div_of_nonneg_right ((pow_le_pow_left₀ hi.1.le hi.2 2).trans hεPower)
            (mul_nonneg hgpos.le hrp.le)
        _ = _ := by field_simp [hgpos.ne', hrp.ne']
    exact add_le_add hfour hTwo

end WP.V5.EndpointCuts
