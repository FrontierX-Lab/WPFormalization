import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneWeakEnergy
import Papers.WP.Proof.Geometry.ActualCuspCutoff.TimeOneNormalization

/-! Quantitative cutoff estimates for the explicit time-one heat integral. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Topology ContDiff

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.CutoffSmoothing
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Spectral.OriginalWeakForm

/-- Time-one smoothing with the original threshold clamp. The comparison
constant in the weak form estimate is independent of the surface. -/
theorem fixed_time_quantitative_smoothing
    (α : ℝ) (hα₀ : 0 < α) (hα : α < 1 / 2) (c : ℝ) (hc : 0 < c) :
    ∃ (R : ℝ), 0 < R ∧ ∃ (M : NNReal) (C : ℝ), 0 < C ∧
      ∀ (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
        (S : Set (OrbitSurface Δ)) (f : OrbitSurface Δ → ℝ) (v : ℝ), 1 < v →
        Measurable f → (∀ q, f q ∈ Icc (0 : ℝ) 1) →
        (∀ q ∈ S, ∀ y ∈ ball q R, f y = 1) →
        weakEnergy Δ (fun q => (f q : ℂ)) ≤ ENNReal.ofReal (c / Real.log v) →
        OrbitSurface.area Δ {q | f q ≠ 0} ≤ ENNReal.ofReal (c * v) →
        let φ := smoothingClamp α ∘ oldQuotientHeatOutput Δ transition f
        LipschitzWith M φ ∧ (∀ q, φ q ∈ Icc (0 : ℝ) 1) ∧ (∀ q ∈ S, φ q = 1) ∧
        weakEnergy Δ (fun q => (φ q : ℂ)) ≤ ENNReal.ofReal (C / Real.log v) ∧
        OrbitSurface.area Δ {q | φ q ≠ 0} ≤ ENNReal.ofReal (C * v) := by
  let K := smoothingClampLip α hα
  have hK : 0 < K := by
    change (0 : ℝ) < (1 - 2 * α)⁻¹
    exact inv_pos.mpr (by linarith)
  let CE := cost K * c
  let CA := α⁻¹ * c
  let C := max CE CA
  have hCe : CE ≤ C := le_max_left _ _
  have hCa : CA ≤ C := le_max_right _ _
  obtain ⟨R,M,hR,hM⟩ := uniform_clamp α hα₀ hα
  refine ⟨R,hR,M,C,(mul_pos (inv_pos.mpr hα₀) hc).trans_le hCa,?_⟩
  intro Δ _ _ S f v hv hm hf hs hEn hArea
  obtain ⟨_,hl,hr,hOne,hA⟩ := hM Δ S f hm hf hs
  refine ⟨hl,hr,hOne,?_,?_⟩
  · obtain ⟨gx,gy,hg⟩ : ∃ gx gy, IsWeakGradient Δ (fun q => (f q : ℂ)) gx gy := by
      by_contra! hn
      have ht : weakEnergy Δ (fun q => (f q : ℂ)) = ⊤ := by
        simp [weakEnergy, hn]
      exact (ne_of_lt (hEn.trans_lt ENNReal.ofReal_lt_top)) ht
    have hE := threshold_weak_energy Δ hm hf hg (smoothing_clamp_lipschitz α hα) hK
    refine hE.trans ((mul_le_mul' le_rfl hEn).trans ?_)
    rw [← ENNReal.ofReal_mul (cost_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hCe (Real.log_pos hv).le
  · have hfA : (∫⁻ q, ENNReal.ofReal (f q) ∂OrbitSurface.area Δ) ≤
        OrbitSurface.area Δ {q | f q ≠ 0} := by
      have hSet : MeasurableSet {q : OrbitSurface Δ | f q ≠ 0} :=
        (measurableSet_singleton (0 : ℝ) |>.preimage hm).compl
      calc
        _ ≤ ∫⁻ q, {q : OrbitSurface Δ | f q ≠ 0}.indicator (fun _ => (1 : ℝ≥0∞)) q
            ∂OrbitSurface.area Δ := by
          apply lintegral_mono
          intro q
          by_cases hq : f q = 0
          · simp [hq]
          · simp only [indicator_of_mem (show q ∈ {q : OrbitSurface Δ | f q ≠ 0} from hq)]
            simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hf q).2
        _ = _ := by
          rw [lintegral_indicator hSet,lintegral_const,one_mul,Measure.restrict_apply_univ]
    refine hA.trans ((mul_le_mul' le_rfl (hfA.trans hArea)).trans ?_)
    rw [← ENNReal.ofReal_inv_of_pos hα₀, ← ENNReal.ofReal_mul (inv_pos.mpr hα₀).le, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCa (zero_le_one.trans hv.le))

end WP.V5.Spectral.PlanarCutoffs.TimeOne
