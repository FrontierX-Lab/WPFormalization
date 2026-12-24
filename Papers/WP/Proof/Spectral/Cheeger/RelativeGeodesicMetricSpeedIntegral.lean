import Papers.WP.Proof.Geometry.ConformalMetricConstruction.MetricPathSlope
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Basic.ENNReal.BigOperators

/-! A continuous metric speed computes variation on the original closed
parameter interval, including both endpoints. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
open WP.V5.Geometry.ConformalNormal.MetricConstruction

namespace WP.Spectral.RelativeGeodesic

/-- The variation of a continuous metric curve is the integral of its
continuous right metric derivative. -/
theorem eVariationOn_eq_integral_of_continuous_right_metric_speed
    {X : Type*} [MetricSpace X] (f : ℝ → X) (g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hNonneg : ∀ t, 0 ≤ g t)
    {a b : ℝ} (hab : a ≤ b)
    (hSpeed : ∀ t ∈ Ico a b, Tendsto (fun s => dist (f s) (f t) / (s-t))
      (𝓝[>] t) (𝓝 (g t))) :
    eVariationOn f (Icc a b) = ENNReal.ofReal (∫ t in a..b, g t) := by
  have hDist (x y : ℝ) (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y) :
      dist (f y) (f x) ≤ ∫ t in x..y, g t := by
    apply dist_le_integral_of_right_speed_bound f g hxy hf.continuousOn hg
    intro t ht ε hε
    have hT := hSpeed t ⟨hx.trans ht.1,ht.2.trans_le hy⟩
    have hBound : ∀ᶠ s in 𝓝[>] t, dist (f s) (f t) / (s-t) < g t + ε :=
      hT.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
    filter_upwards [hBound,eventually_mem_nhdsWithin] with s hs hst
    exact (div_lt_iff₀ (sub_pos.mpr hst)).mp hs |>.le
  have hVar (x y : ℝ) (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y) :
      eVariationOn f (Icc x y) ≤ ENNReal.ofReal (∫ t in x..y, g t) := by
    apply iSup_le
    rintro ⟨n,u,hu,huMem⟩
    have hSum : (∑ i ∈ Finset.range n, edist (f (u (i+1))) (f (u i))) ≤
        ∑ i ∈ Finset.range n, ENNReal.ofReal (∫ t in u i..u (i+1), g t) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal
        (hDist _ _ (hx.trans (huMem i).1) ((huMem (i+1)).2.trans hy) (hu (Nat.le_succ i)))
    calc
      _ ≤ _ := hSum
      _ = ENNReal.ofReal (∫ t in u 0..u n, g t) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ =>
          intervalIntegral.integral_nonneg (hu (Nat.le_succ i)) (fun t _ => hNonneg t)),
          intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hg.intervalIntegrable _ _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (intervalIntegral.integral_mono_interval (huMem 0).1 (hu (Nat.zero_le n)) (huMem n).2
          (Eventually.of_forall hNonneg) (hg.intervalIntegrable x y))
  let V (t : ℝ) := (eVariationOn f (Icc a t)).toReal
  have hVFinite (t : ℝ) (ht : t ∈ Icc a b) : eVariationOn f (Icc a t) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hVar a t le_rfl ht.2 ht.1)
  have hDiff (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      V y - V x = (eVariationOn f (Icc x y)).toReal := by
    have hAdd : eVariationOn f (Icc a x) + eVariationOn f (Icc x y) = eVariationOn f (Icc a y) := by
      simpa only [univ_inter] using eVariationOn.Icc_add_Icc f (s := univ) hx.1 hxy (mem_univ x)
    have h := congrArg ENNReal.toReal hAdd
    rw [ENNReal.toReal_add (hVFinite x hx)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hVar x y hx.1 hy.2 hxy))] at h
    change V x + (eVariationOn f (Icc x y)).toReal = V y at h
    linarith only [h]
  have hDiffLe (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      V y - V x ≤ ∫ t in x..y, g t := by
    rw [hDiff x y hx hy hxy]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hVar x y hx.1 hy.2 hxy)
    rwa [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg hxy (fun t _ => hNonneg t))] at h
  obtain ⟨z,hz,hMax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hg.continuousOn
  have hVcont : ContinuousOn V (Icc a b) := by
    let L : NNReal := ⟨g z,hNonneg z⟩
    apply (show LipschitzOnWith L V (Icc a b) from LipschitzOnWith.of_dist_le_mul ?_).continuousOn
    intro x hx y hy
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm (V x),dist_comm x]
      exact this y hy x hx (le_of_not_ge hxy)
    have hPos : 0 ≤ V y - V x := by rw [hDiff x y hx hy hxy]; exact ENNReal.toReal_nonneg
    have hInt : (∫ t in x..y, g t) ≤ (y-x) * g z := by
      have h := intervalIntegral.integral_mono_on (μ := volume) hxy (hg.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun t (ht : t ∈ Icc x y) => hMax ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩)
      simpa only [intervalIntegral.integral_const,smul_eq_mul] using h
    rw [Real.dist_eq,Real.dist_eq,abs_sub_comm (V x),abs_sub_comm x,
      abs_of_nonneg hPos,abs_of_nonneg (sub_nonneg.mpr hxy),mul_comm]
    exact (hDiffLe x y hx hy hxy).trans hInt
  have hLower := sub_le_integral_of_right_increment_bound (fun t => -V t) (fun t => -g t) hab
    hVcont.neg hg.neg (by
      intro t ht ε hε
      have hSpeedLow : ∀ᶠ s in 𝓝[>] t, g t - ε < dist (f s) (f t) / (s-t) :=
        (hSpeed t ht).eventually (lt_mem_nhds (sub_lt_self _ hε))
      have hInside : ∀ᶠ s : ℝ in 𝓝[>] t, s < b := nhdsWithin_le_nhds (gt_mem_nhds ht.2)
      filter_upwards [hSpeedLow,hInside,eventually_mem_nhdsWithin] with s hs hsb hts
      have hts' : t < s := hts
      have hD := (lt_div_iff₀ (sub_pos.mpr hts')).mp hs
      have hVarD := eVariationOn.edist_le f
        (s := Icc t s) (right_mem_Icc.mpr hts'.le) (left_mem_Icc.mpr hts'.le)
      have hVD := ENNReal.toReal_mono
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hVar t s ht.1 hsb.le hts'.le)) hVarD
      rw [edist_dist,ENNReal.toReal_ofReal dist_nonneg,← hDiff t s ⟨ht.1,ht.2.le⟩
        ⟨ht.1.trans hts'.le,hsb.le⟩ hts'.le] at hVD
      nlinarith only [hD,hVD])
  have hVZero : V a = 0 := by simp [V]
  rw [hVZero,neg_zero,sub_zero,intervalIntegral.integral_neg] at hLower
  apply le_antisymm (hVar a b le_rfl le_rfl hab)
  rw [← ENNReal.ofReal_toReal (hVFinite b ⟨hab,le_rfl⟩)]
  exact ENNReal.ofReal_le_ofReal (by change _ ≤ V b; linarith only [hLower])

end WP.Spectral.RelativeGeodesic
