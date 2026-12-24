import Papers.WP.Proof.Geometry.ActualTrimmedWeakEnergy.ActualTrimmedBoundaryH1Trace

/-! Periodizing genuine weak derivative representatives preserves the SAME
physical cell energy. The true original fundamental-domain budget therefore
controls the actual H1 trace energy used by the inward extension. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem periodized_trace_energy_integrable_eq (ell lo hi : ℝ) (hell : 0 < ell)
    (f gx gy : Plane → ℂ) (qL qR : ℝ → ℂ)
    (ht : hasCylinderH1Traces lo hi f (cylinderWeakPeriodization gx)
      (cylinderWeakPeriodization gy) qL qR)
    (hx : cylinderWeakPeriodization gx =ᵐ[volume.restrict (openCylinder lo hi)] gx)
    (hy : cylinderWeakPeriodization gy =ᵐ[volume.restrict (openCylinder lo hi)] gy)
    (E : ℝ≥0∞) (hE : E < ⊤)
    (hbudget : (∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell gx gy p)
      ∂modeCellMeasure lo hi) ≤ E) :
    Integrable (cylinderWeakPhysicalDensity ell (cylinderWeakPeriodization gx)
      (cylinderWeakPeriodization gy)) (modeCellMeasure lo hi) ∧
    Integrable (cylinderWeakPhysicalDensity ell gx gy) (modeCellMeasure lo hi) ∧
    (∫ p, cylinderWeakPhysicalDensity ell (cylinderWeakPeriodization gx)
      (cylinderWeakPeriodization gy) p ∂modeCellMeasure lo hi) =
    ∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂modeCellMeasure lo hi := by
  have hsub : Ioo lo hi ×ˢ Icc (0 : ℝ) 1 ⊆ openCylinder lo hi := fun _ hp => hp.1
  have hdx := ae_restrict_of_ae_restrict_of_subset hsub hx
  have hdy := ae_restrict_of_ae_restrict_of_subset hsub hy
  have hD : cylinderWeakPhysicalDensity ell (cylinderWeakPeriodization gx)
      (cylinderWeakPeriodization gy) =ᵐ[modeCellMeasure lo hi]
      cylinderWeakPhysicalDensity ell gx gy := by
    filter_upwards [hdx, hdy] with p hp hq
    simp only [cylinderWeakPhysicalDensity, hp, hq]
  have hNN : (∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell
      (cylinderWeakPeriodization gx) (cylinderWeakPeriodization gy) p)
        ∂modeCellMeasure lo hi) ≤ E := by
    have he : (fun p => ENNReal.ofReal (cylinderWeakPhysicalDensity ell
        (cylinderWeakPeriodization gx) (cylinderWeakPeriodization gy) p)) =ᵐ[modeCellMeasure lo hi]
        (fun p => ENNReal.ofReal (cylinderWeakPhysicalDensity ell gx gy p)) :=
      hD.fun_comp ENNReal.ofReal
    exact (lintegral_congr_ae he).le.trans hbudget
  rcases ht with ⟨_, _, _, _, _, hxL, hyL, _, _, _⟩
  have hweight : Continuous (fun p : Plane => ell * Real.cosh p.1) :=
    continuous_const.mul (Real.continuous_cosh.comp continuous_fst)
  have hinv := hweight.inv₀ (fun p => (mul_pos hell (Real.cosh_pos p.1)).ne')
  have hmeas : AEStronglyMeasurable (cylinderWeakPhysicalDensity ell
      (cylinderWeakPeriodization gx) (cylinderWeakPeriodization gy)) (modeCellMeasure lo hi) :=
    (hweight.aestronglyMeasurable.mul (hxL.aestronglyMeasurable.norm.pow 2)).add
      (hinv.aestronglyMeasurable.mul (hyL.aestronglyMeasurable.norm.pow 2))
  have hnonnegative : 0 ≤ᵐ[modeCellMeasure lo hi] cylinderWeakPhysicalDensity ell
      (cylinderWeakPeriodization gx) (cylinderWeakPeriodization gy) :=
    Eventually.of_forall (cylinderWeakPhysicalDensity_nonneg ell hell
      (cylinderWeakPeriodization gx) (cylinderWeakPeriodization gy))
  have hInt : Integrable (cylinderWeakPhysicalDensity ell (cylinderWeakPeriodization gx)
      (cylinderWeakPeriodization gy)) (modeCellMeasure lo hi) :=
    (lintegral_ofReal_ne_top_iff_integrable hmeas hnonnegative).mp
      (ne_of_lt (lt_of_le_of_lt hNN hE))
  exact ⟨hInt, hInt.congr hD, integral_congr_ae hD⟩


end WP.V5.Stage1.FermiCollar
