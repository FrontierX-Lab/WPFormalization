import Papers.WP.Proof.Geometry.ActualNeumannOuterCoefficients.ActualAngularCoefficientEnergy

/-! Actual radial differentiation of the original coefficient integral.
Compactness supplies the required local dominating derivative bound; no such
bound or derivative exchange is assumed as an interface field. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ComplexConjugate

namespace WP.V5.Stage1.FermiCollar

def actualRadialCoefficient (v : ℝ × ℝ → ℂ) (k : ℤ) (r : ℝ) : ℂ :=
  actualCircleCoefficient (fun theta => v (r, theta)) k

theorem continuous_actualCoefficientIntegral (v : ℝ × ℝ → ℂ) (hv : Continuous v) (k : ℤ) :
    Continuous (actualRadialCoefficient v k) := by
  have hj : Continuous
      (fun p : ℝ × ℝ => conj (circleMode k p.2) * v p) :=
    (Complex.continuous_conj.comp ((continuous_circleMode k).comp continuous_snd)).mul hv
  have h := continuous_parametric_integral_of_continuous (μ := volume) (s := Icc (0 : ℝ) 1)
    (f := fun r theta => conj (circleMode k theta) * v (r, theta)) hj isCompact_Icc
  change Continuous (fun r : ℝ => ∫ theta in (0 : ℝ)..1,
    conj (circleMode k theta) * v (r, theta))
  simpa only [integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one] using
      (h : Continuous (fun r : ℝ => ∫ theta in Icc (0 : ℝ) 1,
        conj (circleMode k theta) * v (r, theta)))

theorem hasDerivAt_actualRadialCoefficient (v : ℝ × ℝ → ℂ) (hv : ContDiff ℝ 1 v)
    (k : ℤ) (r0 : ℝ) :
    HasDerivAt (actualRadialCoefficient v k)
      (actualCircleCoefficient (fun theta => fderiv ℝ v (r0, theta) (1, 0)) k) r0 := by
  let F : ℝ → ℝ → ℂ := fun r theta => conj (circleMode k theta) * v (r, theta)
  let D : ℝ → ℝ → ℂ := fun r theta =>
    conj (circleMode k theta) * fderiv ℝ v (r, theta) (1, 0)
  have hD : Continuous (fun p : ℝ × ℝ => D p.1 p.2) :=
    (Complex.continuous_conj.comp ((continuous_circleMode k).comp continuous_snd)).mul
      ((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hcompact : IsCompact (Icc (r0 - 1) (r0 + 1) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image hD.norm.continuousOn
  have hF (r : ℝ) : Continuous (F r) :=
    (Complex.continuous_conj.comp (continuous_circleMode k)).mul
      (hv.continuous.comp (continuous_const.prodMk continuous_id))
  have hDtheta (r : ℝ) : Continuous (D r) :=
    hD.comp (continuous_const.prodMk continuous_id)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (s := Ioo (r0 - 1) (r0 + 1)) (F := F) (F' := D) (bound := fun _ => M)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun r => (hF r).aestronglyMeasurable)
    ((hF r0).intervalIntegrable 0 1).1
    (hDtheta r0).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with theta htheta
      intro r hr
      exact hM ⟨(r, theta), ⟨⟨hr.1.le, hr.2.le⟩, ⟨htheta.1.le, htheta.2⟩⟩, rfl⟩)
    (integrableOn_const (C := M) (by simp : (volume : Measure ℝ) (Ioc 0 1) ≠ ⊤))
    (Filter.Eventually.of_forall fun theta => by
      intro r _
      have hp : HasDerivAt (fun x : ℝ => (x, theta)) (1, 0) r := by
        simpa using (hasDerivAt_id r).prodMk (hasDerivAt_const r theta)
      have hd := ((hv.differentiable (by norm_num)) (r, theta)).hasFDerivAt.comp_hasDerivAt r hp
      simpa only [F, D, Function.comp_apply] using hd.const_mul (conj (circleMode k theta)))
  change HasDerivAt (fun r : ℝ => ∫ theta in (0 : ℝ)..1,
    conj (circleMode k theta) * v (r, theta))
    (∫ theta in (0 : ℝ)..1, conj (circleMode k theta) * fderiv ℝ v (r0, theta) (1, 0)) r0
  simpa only [F, D, intervalIntegral.integral_of_le zero_le_one] using h.2

theorem contDiff_actualRadialCoefficient (v : ℝ × ℝ → ℂ) (hv : ContDiff ℝ 1 v) (k : ℤ) :
    ContDiff ℝ 1 (actualRadialCoefficient v k) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun r => (hasDerivAt_actualRadialCoefficient v hv k r).differentiableAt, ?_⟩
  have heq : deriv (actualRadialCoefficient v k) =
      fun r => actualCircleCoefficient (fun theta => fderiv ℝ v (r, theta) (1, 0)) k :=
    funext fun r => (hasDerivAt_actualRadialCoefficient v hv k r).deriv
  rw [heq]
  exact continuous_actualCoefficientIntegral _
    ((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const) k

/-- The radial coefficient energy is supplied by the actual differential of
the SAME original two-variable function. -/
theorem actualRadialCoefficients_radial_energy (s : Finset ℤ) (v : ℝ × ℝ → ℂ)
    (hv : ContDiff ℝ 1 v) (r : ℝ) :
    ∑ k ∈ s, ‖deriv (actualRadialCoefficient v k) r‖ ^ 2 ≤
      ∫ theta in (0 : ℝ)..1, ‖fderiv ℝ v (r, theta) (1, 0)‖ ^ 2 := by
  have heq (k : ℤ) := (hasDerivAt_actualRadialCoefficient v hv k r).deriv
  simp_rw [heq]
  exact actualCircleCoefficients_bessel s _
    (((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
      (continuous_const.prodMk continuous_id))

end WP.V5.Stage1.FermiCollar
