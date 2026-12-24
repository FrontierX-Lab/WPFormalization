import Papers.WP.Proof.Analysis.CompactAxisNeighborhood
import Papers.WP.Proof.Analysis.DiagonalTaylorAnalytic
import Mathlib.Analysis.Calculus.MeanValue

/-! A compact tube of actual jointly analytic germs vanishing at x=0 has a
uniform bound proportional to x. The derivative in the actual first coordinate
is bounded on a genuine compact rectangle and the real mean-value theorem applies. -/
noncomputable section
namespace WP.V5.Stage1.NormalizedRadius
open WP WP.Analysis Set Filter
open scoped Topology

lemma compact_axis_linear_zero_bound (b : ℝ) (hb : 0 ≤ b) (F : ℂ × ℂ → ℂ)
    (hF : ∀ x ∈ Icc (0:ℝ) b, AnalyticAt ℂ F ((x:ℂ),0))
    (hzero : ∀ s : ℂ, F (0,s)=0) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x ∈ Icc (0:ℝ) b, ∀ s : ℂ, ‖s‖ ≤ r →
      AnalyticAt ℂ F ((x:ℂ),s) ∧ ‖F ((x:ℂ),s)‖ ≤ C*x := by
  let K : Set ℂ := Complex.ofReal '' Icc (0:ℝ) b
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hFa : ∀ z ∈ K, ∀ᶠ p : ℂ × ℂ in 𝓝 (z,0), AnalyticAt ℂ F p := by
    rintro z ⟨x,hx,rfl⟩
    exact (hF x hx).eventually_analyticAt
  obtain ⟨Ω,hΩ,hKΩ,R,hR,hlocal⟩ := compact_axis_uniform_neighborhood K hK
    (fun p => AnalyticAt ℂ F p) hFa
  let r : ℝ := R/2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  have hDcont : ContinuousOn (firstPartial F) (K ×ˢ Metric.closedBall 0 r) := by
    intro p hp
    have hs : ‖p.2‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hp.2
    exact (firstPartial_analyticAt F p (hlocal p.1 (hKΩ hp.1) p.2 (hs.trans_lt hrR))).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := (hK.prod (isCompact_closedBall (0:ℂ) r)).exists_bound_of_continuousOn hDcont
  let C : ℝ := max B 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨r,C,hr,hC,?_⟩
  intro x hx s hs
  have hpoint (t : ℝ) (ht : t ∈ Icc (0:ℝ) b) : AnalyticAt ℂ F ((t:ℂ),s) :=
    hlocal (t:ℂ) (hKΩ ⟨t,ht,rfl⟩) s (hs.trans_lt hrR)
  refine ⟨hpoint x hx,?_⟩
  have hd : ∀ t ∈ Icc (0:ℝ) b,
      HasDerivWithinAt (fun t : ℝ => F ((t:ℂ),s)) (firstPartial F ((t:ℂ),s)) (Icc (0:ℝ) b) t := by
    intro t ht
    have hcurve : HasDerivAt (fun z : ℂ => (z,s)) ((1,0):ℂ × ℂ) (t:ℂ) :=
      (hasDerivAt_id (t:ℂ)).prodMk (hasDerivAt_const (t:ℂ) s)
    have he := (hpoint t ht).differentiableAt.hasFDerivAt.comp_hasDerivAt (t:ℂ) hcurve
    exact he.comp_ofReal.hasDerivWithinAt
  have hbound : ∀ t ∈ Icc (0:ℝ) b, ‖firstPartial F ((t:ℂ),s)‖ ≤ C := by
    intro t ht
    exact (hB ((t:ℂ),s) ⟨⟨t,ht,rfl⟩,by simpa only [Metric.mem_closedBall,dist_zero_right] using hs⟩).trans (le_max_left _ _)
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound (convex_Icc (0:ℝ) b)
    (show (0:ℝ)∈Icc (0:ℝ) b from ⟨le_rfl,hb⟩) hx
  simpa only [hzero s,Complex.ofReal_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hx.1] using he

end WP.V5.Stage1.NormalizedRadius
