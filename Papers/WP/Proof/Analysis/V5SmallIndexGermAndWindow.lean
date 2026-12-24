import Papers.WP.Proof.HigherOrder.V5ActualFiniteModelSmallIndex

noncomputable section
namespace WP.Analysis.V5
open Set Filter
open scoped Topology

lemma complex_germ_equal_of_right_trace (F G : ℂ → ℂ)
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (htrace : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ t → F t = G t) : F =ᶠ[𝓝 0] G := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · convert! (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds using 1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [mem_compl_iff,mem_singleton_iff]
      exact_mod_cast ne_of_gt ht
  have hr : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), F t = G t := by
    filter_upwards [htrace.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht htp
    exact ht htp.le
  exact (hF.frequently_eq_iff_eventually_eq hG).mp (ht.frequently hr.frequently)

lemma quarter_window_ratio_in_radius (h r : ℝ) (hh : 1 ≤ h) (hr : 0 < r)
    (hlarge : 4/r^2 ≤ h) (k : ℕ) (hk : (k:ℝ) ≤ Real.rpow h (1/4:ℝ)) :
    (k:ℝ)/h ≤ r := by
  have hhp : 0 < h := zero_lt_one.trans_le hh
  have hquad := WP.HigherOrder.V5.quarter_window_quadratic_bound h hh k hk
  have hr2 : 0 < r^2 := sq_pos_of_pos hr
  have hl : 4 ≤ h*r^2 := (div_le_iff₀ hr2).mp hlarge
  have hm := mul_le_mul_of_nonneg_right hl hhp.le
  apply (div_le_iff₀ hhp).mpr
  have hk2 : (k:ℝ)^2 ≤ (r*h)^2 := calc
    _ ≤ ((k:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    _ ≤ 4*h := hquad
    _ ≤ h*r^2*h := hm
    _ = (r*h)^2 := by ring
  exact (sq_le_sq₀ (Nat.cast_nonneg (α := ℝ) k) (mul_pos hr hhp).le).mp hk2

end WP.Analysis.V5
