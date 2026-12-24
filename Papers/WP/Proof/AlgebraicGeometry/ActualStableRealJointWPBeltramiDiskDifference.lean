import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiDifferences

/-! A thin tube about the chosen chord suffices for real analytic variation. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology ContDiff ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {p q : E → Plane} {f : E → ℂ → ℂ} {a b : ℂ}

theorem disk_difference (hp : AnalyticAt ℝ p x) (hq : AnalyticAt ℝ q x)
    (hd : ∀ᶠ y in 𝓝 x, (p y =ᵐ[volume] dz (f y)) ∧ (q y =ᵐ[volume] dbar (f y)))
    (h : ∀ᶠ y in 𝓝 x, ∀ z ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 1 (f y) z)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hga : ∀ᶠ v : E × ℂ in 𝓝 (x, a), DifferentiableAt ℂ (f v.1) v.2)
    (hgb : ∀ᶠ v : E × ℂ in 𝓝 (x, b), DifferentiableAt ℂ (f v.1) v.2) :
    AnalyticAt ℝ (fun y => f y b - f y a) x := by
  rw [nhds_prod_eq, Metric.eventually_prod_nhds_iff] at hga hgb
  obtain ⟨pa, hpa, ra, hra, hfa⟩ := hga
  obtain ⟨pb, hpb, rb, hrb, hfb⟩ := hgb
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min (lt_min hra hrb)
    (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)))
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hr'
  refine difference hr hp hq hd ?_ ?_ ?_
  · filter_upwards [h] with y hy t ht z hz
    have hz' := mem_closedBall_zero_iff.mp hz
    apply hy
    have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have ha' : a ∈ ball (0 : ℂ) (1 - r) :=
      mem_ball_zero_iff.mpr (by linarith [hr'.2.1])
    have hb' : b ∈ ball (0 : ℂ) (1 - r) :=
      mem_ball_zero_iff.mpr (by linarith [hr'.2.2])
    have hm := (convex_ball (0 : ℂ) (1 - r)) ha' hb' ht' ht.1 (sub_add_cancel _ _)
    have he : line a b t = (1 - t) • a + t • b := by
      rw [line, sub_smul, one_smul, smul_sub]
      abel
    rw [he, mem_ball_zero_iff]
    exact (norm_add_le _ _).trans_lt
      (by linarith only [mem_ball_zero_iff.mp hm, hz'])
  · filter_upwards [hpa] with y hy z hz
    have he : dist (a + z) a < ra := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact (mem_closedBall_zero_iff.mp hz).trans_lt hr'.1.1
    exact ((hfa hy he).comp z (differentiableAt_const _ |>.add differentiableAt_id))
      |>.differentiableWithinAt
  · filter_upwards [hpb] with y hy z hz
    have he : dist (b + z) b < rb := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact (mem_closedBall_zero_iff.mp hz).trans_lt hr'.1.2
    exact ((hfb hy he).comp z (differentiableAt_const _ |>.add differentiableAt_id))
      |>.differentiableWithinAt

end WP.Analysis.PlanarRegularity.Beltrami
