import Papers.WP.Proof.Geometry.ActualCuspCutoff.QuotientHeatOutput
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalN1CutoffMean

/-! Uniform fixed-time heat smoothing for the literal original weak
energy and support area. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace WP.V5.Spectral.PlanarCutoffs

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar.ClassicalTargets
open MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- The smoothing step uses the printed clamp of the actual heat output.
The radius and constants are fixed before the original surfaces and the
scale parameter. The same original weak energy and area are used. -/
theorem old_quotient_heat_quantitative_cutoff
    (κ : ℍ → Measure ℍ) (hProb : IsProbabilityMeasure (κ UpperHalfPlane.I))
    (hIso : ∀ (A : SL(2,ℝ)) (p : ℍ), κ (A • p) = Measure.map (fun z => A • z) (κ p))
    (k : ℍ → ℍ → ℝ≥0∞) (hk : Measurable (Function.uncurry k))
    (hDensity : ∀ p, κ p = volume.withDensity (k p))
    (hSym : ∀ p q, k p q = k q p)
    (hInvariant : ∀ (A : SL(2,ℝ)) p q, k (A • p) (A • q) = k p q)
    (α : ℝ) (hα₀ : 0 < α) (hα : α < 1/2) (c : ℝ) (hc : 0 < c) :
    ∃ R : ℝ, 0 < R ∧ ∃ M : NNReal, ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
        (S : Set (OrbitSurface Γ)) (f : OrbitSurface Γ → ℝ),
        Measurable f → (∀ q, f q ∈ Icc (0:ℝ) 1) →
        (∀ q ∈ S, ∀ y ∈ ball q R, f y = 1) →
        let u := oldQuotientHeatOutput Γ κ f
        ContDiffOn ℝ 1 (originalRealLift Γ u) upperPlane →
        (∀ z : ℍ, ∃ D : ℝ → ℝ, IntervalIntegrable D volume 0 1 ∧
          oldQuotientHeatOutput Γ κ (fun q => (f q)^2) (OrbitSurface.projection Γ z) -
              (u (OrbitSurface.projection Γ z))^2 = 2 * ∫ t in (0:ℝ)..1, D t ∧
          ∀ t ∈ Icc (0:ℝ) 1, originalGradientNormSq Γ u z ≤ Real.exp (2*t) * D t) →
        weakEnergy Γ (fun q => (u q : ℂ)) ≤ weakEnergy Γ (fun q => (f q : ℂ)) →
        ∀ v : ℝ, 1 < v →
          weakEnergy Γ (fun q => (f q : ℂ)) ≤ ENNReal.ofReal (c / Real.log v) →
          OrbitSurface.area Γ {q | f q ≠ 0} ≤ ENNReal.ofReal (c * v) →
          let φ := smoothingClamp α ∘ u
          LipschitzWith M φ ∧ (∀ q, φ q ∈ Icc (0:ℝ) 1) ∧ (∀ q ∈ S, φ q = 1) ∧
          weakEnergy Γ (fun q => (φ q : ℂ)) ≤ ENNReal.ofReal (C / Real.log v) ∧
          OrbitSurface.area Γ {q | φ q ≠ 0} ≤ ENNReal.ofReal (C * v) := by
  obtain ⟨R,hR,M,hM⟩ := old_quotient_heat_output_literal_cutoff κ hProb hIso k hk hDensity hSym
    hInvariant α hα₀ hα
  let CE := (1 - 2 * α)⁻¹^2 * c
  let CV := α⁻¹ * c
  let C := max CE CV
  have hCe : CE ≤ C := le_max_left _ _
  have hCv : CV ≤ C := le_max_right _ _
  have hC : 0 < C := (mul_pos (inv_pos.mpr hα₀) hc).trans_le hCv
  refine ⟨R,hR,M,C,hC,?_⟩
  intro Γ _ _ S f hf hF hPlateau
  dsimp only
  intro hU hVar hEnergy v hv hInitialEnergy hInitialArea
  obtain ⟨hLip,hRange,hOne,hEN,hArea⟩ := hM Γ S f hf hF hPlateau hU hVar hEnergy
  refine ⟨hLip,hRange,hOne,?_,?_⟩
  · have hlog := Real.log_pos hv
    calc
      _ ≤ ENNReal.ofReal ((1 - 2 * α)⁻¹^2) * ENNReal.ofReal (c / Real.log v) :=
        hEN.trans (mul_le_mul' le_rfl hInitialEnergy)
      _ = ENNReal.ofReal (CE / Real.log v) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [CE]
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hCe hlog.le)
  · calc
      _ ≤ (ENNReal.ofReal α)⁻¹ * ENNReal.ofReal (c * v) :=
        hArea.trans (mul_le_mul' le_rfl hInitialArea)
      _ = ENNReal.ofReal (CV * v) := by
        rw [← ENNReal.ofReal_inv_of_pos hα₀, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp [CV,mul_assoc]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCv (zero_le_one.trans hv.le))

end WP.V5.Spectral.PlanarCutoffs

namespace WP.V5.CuspOpening

open WP.V5.Spectral.PlanarCutoffs WP.Geometry.HyperbolicModel
open WP.V5.Stage1.FermiCollar.ClassicalTargets MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- On the original old quotient the registered classical time-one heat
kernel supplies the uniform smoothing step at the original scale.
The proof uses the actual original clamp and the original weak energy. -/
theorem original_N1_fixed_time_quantitative_smoothing
    (hHeat : ClassicalHyperbolicHeatTimeOne)
    (α : ℝ) (hα₀ : 0 < α) (hα : α < 1/2) (c : ℝ) (hc : 0 < c) :
    ∃ (κ : ℍ → Measure ℍ) (R : ℝ), 0 < R ∧ ∃ (M : NNReal) (C : ℝ), 0 < C ∧
      ∀ (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
        (S : Set (OrbitSurface Γ)) (f : OrbitSurface Γ → ℝ) (v : ℝ), 1 < v →
        Measurable f → (∀ q, f q ∈ Icc (0:ℝ) 1) →
        (∀ q ∈ S, ∀ y ∈ ball q R, f y = 1) →
        MemLp (fun q => (f q : ℂ)) 2 (OrbitSurface.area Γ) →
        weakEnergy Γ (fun q => (f q : ℂ)) ≤ ENNReal.ofReal (c / Real.log v) →
        OrbitSurface.area Γ {q | f q ≠ 0} ≤ ENNReal.ofReal (c * v) →
        let φ := smoothingClamp α ∘ oldQuotientHeatOutput Γ κ f
        LipschitzWith M φ ∧ (∀ q, φ q ∈ Icc (0:ℝ) 1) ∧ (∀ q ∈ S, φ q = 1) ∧
        weakEnergy Γ (fun q => (φ q : ℂ)) ≤ ENNReal.ofReal (C / Real.log v) ∧
        OrbitSurface.area Γ {q | φ q ≠ 0} ≤ ENNReal.ofReal (C * v) := by
  obtain ⟨κ,k,hProb,hIso,hk,hDensity,hSym,hInvariant,hSmooth⟩ := hHeat
  obtain ⟨R,hR,M,C,hC,hConclusion⟩ := old_quotient_heat_quantitative_cutoff
    κ hProb hIso k hk hDensity hSym hInvariant α hα₀ hα c hc
  refine ⟨κ,R,hR,M,C,hC,?_⟩
  intro Γ _ _ S f v hv hMeas hRange hPlateau hL2 hEnergy hArea
  obtain ⟨hU,hVar,hContract⟩ := hSmooth Γ f hMeas hRange hL2
    (hEnergy.trans_lt ENNReal.ofReal_lt_top)
  exact hConclusion Γ S f hMeas hRange hPlateau hU hVar hContract v hv hEnergy hArea

end WP.V5.CuspOpening
