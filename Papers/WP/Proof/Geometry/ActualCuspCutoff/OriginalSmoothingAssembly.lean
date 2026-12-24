import Papers.WP.Proof.Geometry.ActualCuspCutoff.OriginalGradientLipschitz

/-! Assembles the actual N.1 smoothing step on the unchanged old
surface from a single heat output and its independent heat estimates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar.ClassicalTargets
open MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The exact original cutoff satisfies the N.1 Step 5 estimates on the
same surface. The curvature-controlled heat gradient, mass preservation,
energy contraction and heat displacement appear separately, each for
the same supplied heat output. -/
theorem actual_smoothed_cutoff_bounds (α : ℝ) (hα₀ : 0 < α) (hα : α < 1/2)
    (R : ℝ) (S : Set (OrbitSurface Γ)) (f u : OrbitSurface Γ → ℝ)
    (hmf : Measurable f) (hf : ∀ q, f q ∈ Icc 0 1)
    (hPlateau : ∀ q ∈ S, ∀ y ∈ ball q R, f y = 1)
    (hU : ContDiffOn ℝ 1 (originalRealLift Γ u) upperPlane)
    (K : NNReal) (hGrad : ∀ z, originalGradientNormSq Γ u z ≤ (K:ℝ)^2)
    (κ : OrbitSurface Γ → Measure (OrbitSurface Γ)) (hProb : ∀ q, IsProbabilityMeasure (κ q))
    (hHeat : ∀ q, ENNReal.ofReal (u q) = ∫⁻ y, ENNReal.ofReal (f y) ∂κ q)
    (hTail : ∀ q ∈ S, κ q (ball q R)ᶜ ≤ ENNReal.ofReal α)
    (hMass : (∫⁻ q, ENNReal.ofReal (u q) ∂OrbitSurface.area Γ) =
      (∫⁻ q, ENNReal.ofReal (f q) ∂OrbitSurface.area Γ))
    (hEnergy : weakEnergy Γ (fun q => (u q : ℂ)) ≤ weakEnergy Γ (fun q => (f q : ℂ))) :
    let φ := smoothingClamp α ∘ u
    LipschitzWith (smoothingClampLip α hα*K) φ ∧
      (∀ q, φ q ∈ Icc 0 1) ∧ (∀ q ∈ S, φ q = 1) ∧
      weakEnergy Γ (fun q => (φ q : ℂ)) ≤
        ENNReal.ofReal ((1-2*α)⁻¹^2) * weakEnergy Γ (fun q => (f q : ℂ)) ∧
      OrbitSurface.area Γ {q | φ q ≠ 0} ≤
        (ENNReal.ofReal α)⁻¹ * OrbitSurface.area Γ {q | f q ≠ 0} := by
  have hLip := original_lipschitz_of_gradient_bound Γ u hU K hGrad
  have hHigh (q : OrbitSurface Γ) (hq : q ∈ S) : 1-α ≤ u q := by
    have : IsProbabilityMeasure (κ q) := hProb q
    have he := heat_plateau_of_displacement (κ q) (ball q R) isOpen_ball.measurableSet α hα₀.le
      (hTail q hq) f (hPlateau q hq)
    rw [←hHeat q] at he
    by_contra! hBad
    exact (not_lt_of_ge he) ((ENNReal.ofReal_lt_ofReal_iff (by linarith : (0:ℝ) < 1-α)).mpr hBad)
  obtain ⟨hφ,hRange,hOne⟩ := smoothed_cutoff_plateau α hα hLip S hHigh
  have hEn := (smoothed_original_cutoff_form_energy Γ α hα₀ hα u hU).trans
    (mul_le_mul' le_rfl hEnergy)
  have hSupport := smoothed_cutoff_support_area (OrbitSurface.area Γ) α hα₀ hα hLip.continuous.measurable
  rw [hMass] at hSupport
  have hIntegrate : (∫⁻ q, ENNReal.ofReal (f q) ∂OrbitSurface.area Γ) ≤
      OrbitSurface.area Γ {q | f q ≠ 0} := by
    have hSet : MeasurableSet {q : OrbitSurface Γ | f q ≠ 0} :=
      (measurableSet_singleton (0:ℝ) |>.preimage hmf).compl
    calc
      _ ≤ ∫⁻ q, {q : OrbitSurface Γ | f q ≠ 0}.indicator (fun _ => (1:ℝ≥0∞)) q
          ∂OrbitSurface.area Γ := by
        apply lintegral_mono
        intro q
        by_cases hq : f q = 0
        · simp [hq]
        · simp only [indicator_of_mem (show q ∈ {q : OrbitSurface Γ | f q ≠ 0} from hq)]
          simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hf q).2
      _ = _ := by
        rw [lintegral_indicator hSet,lintegral_const,one_mul,Measure.restrict_apply_univ]
  exact ⟨hφ,hRange,hOne,hEn,hSupport.trans (mul_le_mul' le_rfl hIntegrate)⟩

end WP.V5.Spectral.PlanarCutoffs
