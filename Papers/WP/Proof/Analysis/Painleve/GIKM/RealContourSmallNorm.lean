import Papers.WP.Proof.Analysis.Painleve.GIKM.RealLineCauchyFourier
import Mathlib.Topology.MetricSpace.Contracting

/-! The L² singular-integral equation for a bounded scalar jump on the
straight real contour. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Filter MeasureTheory
open scoped ENNReal NNReal

private abbrev LineL2 := Lp ℂ 2 (volume : Measure ℝ)

private lemma mulJump_memLp (w f : LineL2) {q : ℝ≥0}
    (hBound : ∀ᵐ x ∂(volume : Measure ℝ), ‖w x‖ ≤ q) :
    MemLp (fun x => w x * f x) 2 volume := by
  apply (Lp.memLp f).of_le_mul
  · exact (Lp.aestronglyMeasurable w).mul (Lp.aestronglyMeasurable f)
  · filter_upwards [hBound] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- Multiplication by the original bounded jump density on the real line. -/
def mulJump (w f : LineL2) {q : ℝ≥0}
    (hBound : ∀ᵐ x ∂(volume : Measure ℝ), ‖w x‖ ≤ q) : LineL2 :=
  (mulJump_memLp w f hBound).toLp (fun x => w x * f x)

private theorem norm_mulJump_le (w f : LineL2) {q : ℝ≥0}
    (hBound : ∀ᵐ x ∂(volume : Measure ℝ), ‖w x‖ ≤ q) :
    ‖mulJump w f hBound‖ ≤ (q : ℝ) * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hBound, (mulJump_memLp w f hBound).coeFn_toLp] with x hw hx
  rw [show mulJump w f hBound x = w x * f x from hx, norm_mul]
  exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)

private theorem mulJump_sub (w f g : LineL2) {q : ℝ≥0}
    (hBound : ∀ᵐ x ∂(volume : Measure ℝ), ‖w x‖ ≤ q) :
    mulJump w (f - g) hBound = mulJump w f hBound - mulJump w g hBound := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub f g, Lp.coeFn_sub (mulJump w f hBound) (mulJump w g hBound),
    (mulJump_memLp w (f - g) hBound).coeFn_toLp, (mulJump_memLp w f hBound).coeFn_toLp,
    (mulJump_memLp w g hBound).coeFn_toLp] with x ha hb hc hd he
  rw [hb, show mulJump w (f - g) hBound x = w x * (f - g) x from hc,
    Pi.sub_apply, show mulJump w f hBound x = w x * f x from hd,
    show mulJump w g hBound x = w x * g x from he, ha, Pi.sub_apply, mul_sub]

/-- The original real-line singular integral for a small scalar jump
has a unique L² correction, with the exact geometric resolvent bound. -/
theorem existsUnique_real_line_small_norm_correction
    (w : LineL2) {q : ℝ≥0} (hq : q < 1)
    (hBound : ∀ᵐ x ∂(volume : Measure ℝ), ‖w x‖ ≤ q) :
    ∃! u : LineL2,
      u = lowerCauchyProjection (w + mulJump w u hBound) ∧
        ‖u‖ ≤ ‖w‖ / (1 - (q : ℝ)) := by
  let T (u : LineL2) := lowerCauchyProjection (w + mulJump w u hBound)
  have hT : ContractingWith q T := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    dsimp [T]
    rw [← lowerCauchyProjection_sub, add_sub_add_left_eq_sub, ← mulJump_sub]
    exact (norm_lowerCauchyProjection_le _).trans (norm_mulJump_le w (u - v) hBound)
  obtain ⟨u, hu, _, _⟩ := hT.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨u, ⟨hu.eq.symm, ?_⟩, fun v hv => ?_⟩
  · have hh : ‖u‖ ≤ ‖w‖ + (q : ℝ) * ‖u‖ := calc
      _ = ‖T u‖ := congrArg norm hu.eq.symm
      _ ≤ ‖w + mulJump w u hBound‖ := norm_lowerCauchyProjection_le _
      _ ≤ ‖w‖ + ‖mulJump w u hBound‖ := norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl (norm_mulJump_le w u hBound)
    have hq' : (q : ℝ) < 1 := by exact_mod_cast hq
    apply (le_div_iff₀ (sub_pos.mpr hq')).mpr
    nlinarith
  · exact (hT.eq_or_edist_eq_top_of_fixedPoints hv.1.symm hu).resolve_right (edist_ne_top _ _)

end WP.Analysis.PainleveCauchyActual
