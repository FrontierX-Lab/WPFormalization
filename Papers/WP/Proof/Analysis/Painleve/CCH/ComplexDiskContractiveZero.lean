import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.MetricSpace.Contracting

/-! A zero is produced by the actual contracting Newton correction on a
complete closed complex disk. No global contraction or root-existence input. -/
noncomputable section
namespace WP.Analysis.PainleveEntranceSequence
open Set Complex Metric NNReal

/-- Fixed-slope Newton correction, with its original target retained. -/
def diskNewtonMap (f : ℂ → ℂ) (v c z : ℂ) : ℂ := z - (f z - v) / c

theorem contractive_disk_zero (f : ℂ → ℂ) (a v c : ℂ) (r : ℝ)
    (hc : c ≠ 0) (hr : 0 < r) (ha : AnalyticOnNhd ℂ f (closedBall a r))
    (hd : ∀ z ∈ closedBall a r, ‖deriv f z - c‖ ≤ ‖c‖ / 2)
    (hcenter : ‖f a - v‖ ≤ r * ‖c‖ / 2) :
    ∃ w ∈ closedBall a r, f w = v ∧ ‖w - a‖ ≤ (2 / ‖c‖) * ‖f a - v‖ := by
  let S := closedBall a r
  let G := diskNewtonMap f v c
  have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hG (z : ℂ) (hz : z ∈ S) :
      HasDerivAt G (1 - deriv f z / c) z := by
    exact (hasDerivAt_id z).sub
      (((ha z hz).differentiableAt.hasDerivAt.sub_const v).div_const c)
  have hGnorm (z : ℂ) (hz : z ∈ S) : ‖1 - deriv f z / c‖ ≤ (1 / 2 : ℝ) := by
    have he : 1 - deriv f z / c = -(deriv f z - c) / c := by field_simp; ring
    rw [he, norm_div, norm_neg]
    apply (div_le_iff₀ hcp).mpr
    linarith [hd z hz]
  have hL (z : ℂ) (hz : z ∈ S) (w : ℂ) (hw : w ∈ S) :
      dist (G z) (G w) ≤ (1 / 2 : ℝ) * dist z w := by
    simpa only [dist_eq_norm] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun p hp => (hG p hp).hasDerivWithinAt) hGnorm (convex_closedBall a r) hw hz
  have haS : a ∈ S := mem_closedBall_self hr.le
  have hcenterG : dist (G a) a ≤ r / 2 := by
    rw [dist_eq_norm]
    have he : G a - a = -(f a - v) / c := by dsimp [G, diskNewtonMap]; ring
    rw [he, norm_div, norm_neg]
    exact (div_le_iff₀ hcp).mpr (by nlinarith)
  have hmap : MapsTo G S S := by
    intro z hz
    apply mem_closedBall.mpr
    have hh := dist_triangle (G z) (G a) a
    have hzdist := mem_closedBall.mp hz
    linarith [hL z hz a haS]
  let g : S → S := hmap.restrict G S S
  have hg : ContractingWith (1 / 2 : ℝ≥0) g := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro z w
    exact hL z z.property w w.property
  let : Nonempty S := ⟨⟨a, haS⟩⟩
  let : CompleteSpace S := isClosed_closedBall.isComplete.completeSpace_coe
  let w : S := hg.fixedPoint g
  have hfix : G w = (w : ℂ) := congrArg Subtype.val hg.fixedPoint_isFixedPt
  have hfw : f w = v := by
    have he : (f w - v) / c = 0 := by dsimp [G, diskNewtonMap] at hfix; linear_combination -hfix
    exact sub_eq_zero.mp ((div_eq_zero_iff).mp he |>.resolve_right hc)
  have hdist := hg.dist_le_of_fixedPoint (⟨a, haS⟩ : S) hg.fixedPoint_isFixedPt
  have hbound : ‖(w : ℂ) - a‖ ≤ (2 / ‖c‖) * ‖f a - v‖ := by
    have he : dist (⟨a, haS⟩ : S) (g ⟨a, haS⟩) = ‖f a - v‖ / ‖c‖ := by
      change dist a (G a) = _
      rw [dist_comm, dist_eq_norm]
      have he : G a - a = -(f a - v) / c := by dsimp [G, diskNewtonMap]; ring
      rw [he, norm_div, norm_neg]
    rw [he] at hdist
    change dist a (w : ℂ) ≤ _ at hdist
    rw [dist_comm, dist_eq_norm] at hdist
    norm_num at hdist
    convert hdist using 1
    ring
  exact ⟨w, w.property, hfw, hbound⟩

end WP.Analysis.PainleveEntranceSequence
