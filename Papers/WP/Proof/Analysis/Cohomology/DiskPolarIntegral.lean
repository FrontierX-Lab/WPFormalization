module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open Set MeasureTheory
open scoped Real

noncomputable section

namespace DiskPolarIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem continuous_polarCoord_symm : Continuous Complex.polarCoord.symm := by
  change Continuous (Complex.equivRealProdCLM.symm ∘ polarCoord.symm)
  exact Complex.equivRealProdCLM.symm.continuous.comp _root_.continuous_polarCoord_symm

/-- The actual complex Lebesgue integral on a closed disk is its polar rectangle integral.
The angular slit and the origin are handled by Mathlib's almost-everywhere change of variables.
No integrability assumption is needed for this equality of Bochner integrals. -/
theorem integral_closedBall_zero_eq_polar_rectangle (f : ℂ → E) (R : ℝ) :
    (∫ z in Metric.closedBall (0 : ℂ) R, f z) =
      ∫ p in Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 • f (Complex.polarCoord.symm p) := by
  classical
  calc
    (∫ z in Metric.closedBall (0 : ℂ) R, f z) =
        ∫ z, (Metric.closedBall (0 : ℂ) R).indicator f z :=
      (integral_indicator measurableSet_closedBall).symm
    _ = ∫ p in polarCoord.target,
        p.1 • (Metric.closedBall (0 : ℂ) R).indicator f
          (Complex.polarCoord.symm p) :=
      (Complex.integral_comp_polarCoord_symm _).symm
    _ = ∫ p in polarCoord.target,
        (Iic R ×ˢ (univ : Set ℝ)).indicator
          (fun p => p.1 • f (Complex.polarCoord.symm p)) p := by
      refine setIntegral_congr_fun polarCoord.open_target.measurableSet ?_
      intro p hp
      have hpos : 0 < p.1 := hp.1
      have hmem : Complex.polarCoord.symm p ∈ Metric.closedBall (0 : ℂ) R ↔ p.1 ≤ R := by
        simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm,
          abs_of_pos hpos]
      simp only [Set.indicator_apply, hmem, mem_prod, mem_Iic, mem_univ, and_true]
      split_ifs <;> simp only [smul_zero]
    _ = ∫ p in polarCoord.target ∩ (Iic R ×ˢ (univ : Set ℝ)),
        p.1 • f (Complex.polarCoord.symm p) :=
      setIntegral_indicator (measurableSet_Iic.prod MeasurableSet.univ)
    _ = _ := by
      have hset : polarCoord.target ∩ (Iic R ×ˢ (univ : Set ℝ)) =
          Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := by
        ext p
        simp only [polarCoord_target, mem_inter_iff, mem_prod, mem_Ioi, mem_Ioo,
          mem_Iic, mem_univ, and_true, mem_Ioc]
        tauto
      rw [hset]

/-- A continuous function on the complex plane is integrable after polar substitution on
every compact radial/angular rectangle. This supplies the hypothesis of Fubini below. -/
theorem integrableOn_polar_rectangle {f : ℂ → E} (hf : Continuous f) (R : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p))
      (Ioc (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) := by
  have hcont : Continuous (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p)) :=
    continuous_fst.smul (hf.comp continuous_polarCoord_symm)
  exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)

/-- Polar integration over an actual closed complex disk, with the radial Jacobian and
oriented one-dimensional interval integrals. -/
theorem integral_closedBall_zero_eq_polar {f : ℂ → E} (hf : Continuous f)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ z in Metric.closedBall (0 : ℂ) R, f z) =
      ∫ r in (0 : ℝ)..R, ∫ θ in (-Real.pi)..Real.pi,
        r • f (Complex.polarCoord.symm (r, θ)) := by
  rw [integral_closedBall_zero_eq_polar_rectangle]
  rw [Measure.volume_eq_prod]
  rw [setIntegral_prod _ (by
    simpa only [← Measure.volume_eq_prod] using integrableOn_polar_rectangle hf R)]
  simp_rw [intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),
    integral_Ioc_eq_integral_Ioo]

end DiskPolarIntegral
