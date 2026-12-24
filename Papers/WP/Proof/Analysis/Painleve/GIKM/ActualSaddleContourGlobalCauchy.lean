import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourGlobalDerivative
import Papers.WP.Proof.Analysis.Painleve.GIKM.CurvedCauchyRemainderL2
import Papers.WP.Proof.Analysis.Painleve.GIKM.GlobalCauchyRemainderSchur

/-! The actual saddle contour has a globally bounded Cauchy remainder. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Set MeasureTheory PainleveCauchyActual
open scoped ENNReal

/-- The original curved-minus-straight saddle kernel decays with both
original parameters, uniformly in the positive deformation scale. -/
theorem norm_saddleContour_cauchy_remainder_le {a : ℝ} (ha : 0 < a) (x s : ℝ) :
    ‖curvedCauchyRemainder (saddleContour a) (saddleContourDeriv a) (x, s)‖ ≤
      (1600 / 3 : ℝ) / (1 + |x| + |s|) := by
  let m := (3 * a / 2) * (1 + |x| + |s|)
  have hPos : 0 < 1 + |x| + |s| := by positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have h := norm_curved_cauchy_sub_straight_le (saddleContour a) (saddleContourDeriv a)
    x s m (800 * a) hm (by positivity)
    (fun t _ => saddleContour_hasDerivAt a t)
    (fun t _ => norm_saddleContourDeriv_sub_le ha.le t s)
    (saddleContour_global_chord_with_radius ha x s)
  refine h.trans_eq ?_
  dsimp [m]
  field_simp [ha.ne', hPos.ne']
  ring

theorem measurable_saddleContourCauchyRemainder (a : ℝ) :
    Measurable (curvedCauchyRemainder (saddleContour a) (saddleContourDeriv a)) := by
  have hC := (saddleContour_continuous a).measurable
  have hD := (continuous_saddleContourDeriv a).measurable
  change Measurable (fun p : ℝ × ℝ =>
    saddleContourDeriv a p.2 / (saddleContour a p.2 - saddleContour a p.1) -
      ((p.2 : ℂ) - (p.1 : ℂ))⁻¹)
  fun_prop

/-- The literal diagonal remainder integral for the actual unbounded saddle
contour has an explicit L² bound on its entire original real parameter line. -/
theorem saddleContour_cauchy_remainder_lintegral_square {a : ℝ} (ha : 0 < a)
    {f : ℝ → ℂ} (hf : Measurable f) :
    (∫⁻ x : ℝ, ‖∫ s : ℝ, curvedCauchyRemainder
        (saddleContour a) (saddleContourDeriv a) (x, s) * f s‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal (2 * (1600 / 3 : ℝ) * Real.pi) ^ (2 : ℕ) *
        ∫⁻ s : ℝ, ‖f s‖ₑ ^ (2 : ℕ) := by
  exact inverse_combined_radius_kernel_lintegral_square
    (measurable_saddleContourCauchyRemainder a) hf (by norm_num)
    (norm_saddleContour_cauchy_remainder_le ha)

/-- The literal global saddle remainder defines an L² function for every
measurable L² input, with a bound uniform in the saddle scale. -/
theorem saddleContour_cauchy_remainder_memLp {a : ℝ} (ha : 0 < a)
    {f : ℝ → ℂ} (hf : Measurable f) (hf₂ : MemLp f 2 volume) :
    let K := curvedCauchyRemainder (saddleContour a) (saddleContourDeriv a)
    let g := fun x => ∫ s : ℝ, K (x, s) * f s
    (∀ᵐ x ∂volume, Integrable (fun s => K (x, s) * f s) volume) ∧
      MemLp g 2 volume ∧
      eLpNorm g 2 volume ≤
        ENNReal.ofReal (2 * (1600 / 3 : ℝ) * Real.pi) * eLpNorm f 2 volume := by
  exact inverse_combined_radius_kernel_memLp
    (measurable_saddleContourCauchyRemainder a) hf hf₂ (by norm_num)
    (norm_saddleContour_cauchy_remainder_le ha)

end WP.Analysis.PainleveKapaevSaddleActual
