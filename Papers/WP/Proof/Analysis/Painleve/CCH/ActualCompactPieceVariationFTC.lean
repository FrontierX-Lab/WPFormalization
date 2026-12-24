import Papers.WP.Proof.Analysis.Painleve.CCH.NativeExpandedLowerComparison

/-! The actual compact-time variant: no derivative or slit condition is needed
outside the integration interval. The real deformation parameter is unrestricted. -/
noncomputable section
namespace WP.Analysis.PainleveNativeContourVariation
open Complex Set Filter MeasureTheory
open scoped Topology

lemma hasDerivAt_real_compactUnitIntegral {F G : ℝ → ℝ → ℂ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (univ ×ˢ Icc 0 1))
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (univ ×ˢ Icc 0 1))
    (hd : ∀ x t : ℝ, t ∈ Icc (0 : ℝ) 1 → HasDerivAt (fun y => F y t) (G x t) x)
    (x : ℝ) : HasDerivAt (fun y => ∫ t : ℝ in (0 : ℝ)..1, F y t)
      (∫ t : ℝ in (0 : ℝ)..1, G x t) x := by
  have hsliceF (y : ℝ) : ContinuousOn (F y) (Icc (0 : ℝ) 1) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨mem_univ _, ht⟩)
  have hsliceG (y : ℝ) : ContinuousOn (G y) (Icc (0 : ℝ) 1) :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨mem_univ _, ht⟩)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))).exists_bound_of_continuousOn
      (hG.mono (prod_mono (subset_univ _) Subset.rfl))
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (s := Metric.ball x 1) (bound := fun _ => C)
    (Metric.ball_mem_nhds x (by norm_num)) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards with y using
      (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (hsliceF y)).def'.aestronglyMeasurable
  · exact ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (hsliceF x)
  · exact (ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
      (hsliceG x)).def'.aestronglyMeasurable
  · apply ae_of_all
    intro t ht y hy
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using uIoc_subset_uIcc ht
    exact hC (y, t) ⟨Metric.ball_subset_closedBall hy, ht'⟩
  · apply ae_of_all
    intro t ht y _
    exact hd y t (by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using uIoc_subset_uIcc ht)

theorem actualCompactPieceVariation_hasDerivAt {F G B : ℝ → ℝ → ℂ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (univ ×ˢ Icc 0 1))
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (univ ×ˢ Icc 0 1))
    (hl : ∀ x t : ℝ, t ∈ Icc (0 : ℝ) 1 → HasDerivAt (fun y => F y t) (G x t) x)
    (hp : ∀ x t : ℝ, t ∈ Icc (0 : ℝ) 1 → HasDerivAt (B x) (G x t) t)
    (x : ℝ) : HasDerivAt (fun y => ∫ t : ℝ in (0 : ℝ)..1, F y t) (B x 1 - B x 0) x := by
  have hslice : ContinuousOn (G x) (Icc (0 : ℝ) 1) :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨mem_univ _, ht⟩)
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hp x t (by
    simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht))
      (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hslice)
  simpa only [ht] using hasDerivAt_real_compactUnitIntegral hF hG hl x

theorem actualCompactPiecesVariation_constant {ι : Type*} [Fintype ι]
    {F G B : ι → ℝ → ℝ → ℂ}
    (hF : ∀ i, ContinuousOn (fun p : ℝ × ℝ => F i p.1 p.2) (univ ×ˢ Icc 0 1))
    (hG : ∀ i, ContinuousOn (fun p : ℝ × ℝ => G i p.1 p.2) (univ ×ˢ Icc 0 1))
    (hl : ∀ i x t, t ∈ Icc (0 : ℝ) 1 → HasDerivAt (fun y => F i y t) (G i x t) x)
    (hp : ∀ i x t, t ∈ Icc (0 : ℝ) 1 → HasDerivAt (B i x) (G i x t) t)
    (hclosed : ∀ x, ∑ i, (B i x 1 - B i x 0) = 0) (x y : ℝ) :
    (∑ i, ∫ t : ℝ in (0 : ℝ)..1, F i x t) =
      ∑ i, ∫ t : ℝ in (0 : ℝ)..1, F i y t := by
  have hd (z : ℝ) : HasDerivAt (fun w => ∑ i, ∫ t : ℝ in (0 : ℝ)..1, F i w t) 0 z := by
    have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      actualCompactPieceVariation_hasDerivAt (hF i) (hG i) (hl i) (hp i) z)
    simpa only [hclosed z] using hh
  exact is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) x y

end WP.Analysis.PainleveNativeContourVariation
