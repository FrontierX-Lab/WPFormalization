import Papers.WP.Proof.Geometry.ActualWeakOuterFourier.OriginalWeakTraceModeBudget
import Papers.WP.Proof.Geometry.ActualNeumannH1Extension.OriginalH1PartialSums

/-! The original arbitrary H1 trace supplies the full inward H1 recovery.
The same old finite Fourier construction is retained, and its Cauchy and
trace limits are now proved without continuity of the boundary function. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem weak_trace_inward_L2_mode_series (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (f gx gy : Plane → ℂ) (qL qR : ℝ → ℂ)
    (ht : hasCylinderH1Traces R (R + 1) f gx gy qL qR) :
    let u := inwardFourierProfiles ell R (actualCircleCoefficient qL)
    let hu := fun k : ℤ => contDiff_inwardFourierProfiles ell R hell.ne'
      (actualCircleCoefficient qL) k
    Summable (fun k : ℤ => modeL2 0 R k (u k) (hu k).continuous) ∧
    Summable (fun k : ℤ => modeL2 0 R k (deriv (u k)) ((hu k).continuous_deriv le_rfl)) ∧
    Summable (fun k : ℤ => modeL2 0 R k
      (fun r => u k r * ((2 * Real.pi * (k : ℝ) : ℝ) * Complex.I))
      ((hu k).continuous.mul continuous_const)) := by
  let u := inwardFourierProfiles ell R (actualCircleCoefficient qL)
  have hu (k : ℤ) : ContDiff ℝ 1 (u k) :=
    contDiff_inwardFourierProfiles ell R hell.ne' _ k
  have hE := (original_weak_trace_inward_energy_series ell R hell hR hsmall f gx gy qL qR ht).1
  have hq : MemLp qL 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have hq := ht.2.2.2.2.2.2.2.1
    simpa only [circleMeasure, restrict_Ioc_eq_restrict_Icc] using hq
  have htrace := (actualCircleCoefficients_full_parseval_L2 qL hq).summable
  have h0 : Summable (fun k : ℤ => ∫ r in Ioo 0 R, ‖u k r‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => sq_nonneg _))
      (fun k => inwardFourierProfiles_value_integral_le ell R hell hR _ k) (htrace.mul_left R)
  have h1 : Summable (fun k : ℤ => ∫ r in Ioo 0 R, ‖deriv (u k) r‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => sq_nonneg _))
      (fun k => (physicalModeEnergy_controls_cell ell R _ hell hR (u k) (hu k)).1)
      (hE.mul_left ell⁻¹)
  have h2 : Summable (fun k : ℤ => ∫ r in Ioo 0 R,
      (2 * Real.pi * |(k : ℝ)|) ^ 2 * ‖u k r‖ ^ 2) :=
    Summable.of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (fun k => (physicalModeEnergy_controls_cell ell R _ hell hR (u k) (hu k)).2)
      (hE.mul_left (ell * Real.cosh R))
  refine ⟨cylinder_modes_summable_L2 0 R u (fun k => (hu k).continuous) h0,
    cylinder_modes_summable_L2 0 R _ (fun k => (hu k).continuous_deriv le_rfl) h1, ?_⟩
  apply cylinder_modes_summable_L2 0 R _ (fun k => (hu k).continuous.mul continuous_const)
  convert h2 using 1
  funext k
  apply integral_congr_ae
  filter_upwards with r
  change ‖u k r * ((2 * Real.pi * (k : ℝ) : ℝ) * Complex.I)‖ ^ 2 =
    (2 * Real.pi * |(k : ℝ)|) ^ 2 * ‖u k r‖ ^ 2
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one, mul_pow, sq_abs]
  ring

theorem original_weak_inward_sequence_H1_cauchy (ell R : ℝ) (hell : 0 < ell) (hR : 0 ≤ R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (f gx gy : Plane → ℂ) (qL qR : ℝ → ℂ)
    (ht : hasCylinderH1Traces R (R + 1) f gx gy qL qR) :
    cylinderH1Cauchy 0 R (originalInwardSequence ell R (fun p => qL p.2)) := by
  obtain ⟨h0, h1, h2⟩ := weak_trace_inward_L2_mode_series ell R hell hR hsmall f gx gy qL qR ht
  let u := inwardFourierProfiles ell R (actualCircleCoefficient qL)
  have hu (k : ℤ) : ContDiff ℝ 1 (u k) :=
    contDiff_inwardFourierProfiles ell R hell.ne' _ k
  intro epsilon heps
  have he : 0 < epsilon / 3 := by positivity
  obtain ⟨N0, H0⟩ := finiteCylinderModes_eLpNorm_cauchy 0 R u
    (fun k => (hu k).continuous) h0 (epsilon / 3) he
  obtain ⟨N1, H1⟩ := finiteCylinderModes_eLpNorm_cauchy 0 R (fun k => deriv (u k))
    (fun k => (hu k).continuous_deriv le_rfl) h1 (epsilon / 3) he
  obtain ⟨N2, H2⟩ := finiteCylinderModes_eLpNorm_cauchy 0 R
    (fun k r => u k r * ((2 * Real.pi * (k : ℝ) : ℝ) * Complex.I))
    (fun k => (hu k).continuous.mul continuous_const) h2 (epsilon / 3) he
  refine ⟨max N0 (max N1 N2), ?_⟩
  intro m n hm hn
  have h0mn := H0 m n ((le_max_left _ _).trans hm) ((le_max_left _ _).trans hn)
  have h1mn := H1 m n ((le_max_left _ _).trans ((le_max_right _ _).trans hm))
    ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have h2mn := H2 m n ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hsum := ENNReal.add_lt_add (ENNReal.add_lt_add h0mn h1mn) h2mn
  have hsplit : ENNReal.ofReal (epsilon / 3) + ENNReal.ofReal (epsilon / 3) +
      ENNReal.ofReal (epsilon / 3) = ENNReal.ofReal epsilon := by
    rw [← ENNReal.ofReal_add he.le he.le,
      ← ENNReal.ofReal_add (add_nonneg he.le he.le) he.le]
    congr 1
    ring
  rw [hsplit] at hsum
  unfold cylinderH1Distance
  rw [originalInwardSequence_DX ell R hell.ne' _ m,
    originalInwardSequence_DX ell R hell.ne' _ n,
    originalInwardSequence_DY ell R hell.ne' _ m,
    originalInwardSequence_DY ell R hell.ne' _ n]
  have hcoeff : (fun k => actualRadialCoefficient (fun p => qL p.2) k R) =
      actualCircleCoefficient qL := rfl
  simpa only [cylinderMeasure, cylinderCell, modeCellMeasure, originalInwardSequence, u,
    hcoeff] using hsum

theorem original_weak_outer_H1_extension (ell R : ℝ) (hell : 0 < ell) (hR : 0 < R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (f gx gy : Plane → ℂ) (qL qR : ℝ → ℂ)
    (ht : hasCylinderH1Traces R (R + 1) f gx gy qL qR) :
    ∃ u dx dy : Plane → ℂ, ∃ q0 : ℝ → ℂ,
      hasCylinderH1Traces 0 R u dx dy q0 qL ∧
      cylinderH1Converges 0 R (originalInwardSequence ell R (fun p => qL p.2)) u dx dy := by
  have hsmooth := originalInwardSequence_smooth ell R hell.ne' (fun p => qL p.2)
  have hcauchy := original_weak_inward_sequence_H1_cauchy ell R hell hR.le hsmall f gx gy qL qR ht
  obtain ⟨u, dx, dy, q0, q1, hinner, hconv, hleft, _hright⟩ :=
    ApprovedClassical.cylinder_h1_completion_gluing.1 0 R hR
      (originalInwardSequence ell R (fun p => qL p.2)) hsmooth hcauchy
  have hq := ht.2.2.2.2.2.2.2.1
  have hqI : MemLp qL 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
    simpa only [circleMeasure, restrict_Ioc_eq_restrict_Icc] using hq
  have htrace := (actualCircleProjection_eLpNorm_tendsto_zero_L2 qL hqI).comp
    symmetricModeCutoff_exhaustive
  have htrace' : cylinderTraceConverges R
      (originalInwardSequence ell R (fun p => qL p.2)) qL := by
    simpa only [cylinderTraceConverges, circleMeasure, Function.comp_def,
      originalInwardSequence_trace] using htrace
  rcases hinner with ⟨hw, hp, hpx, hpy, hu, hx, hy, hq0, _hq1, _happrox⟩
  refine ⟨u, dx, dy, q0, ?_, hconv⟩
  exact ⟨hw, hp, hpx, hpy, hu, hx, hy, hq0, hq,
    originalInwardSequence ell R (fun p => qL p.2), hsmooth, hconv, hleft, htrace'⟩

end WP.V5.Stage1.FermiCollar
