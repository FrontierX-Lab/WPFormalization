import Papers.WP.Proof.Analysis.V5CriticalCommonArcs
import Papers.WP.Proof.Analysis.V5CriticalOuterDecay
import Papers.WP.Proof.Volumes.PointMassCompactIntegral

noncomputable section
namespace WP.Analysis.V5
open Set MeasureTheory

lemma critical_outer_integral (P : PsiTheory) (δ ε C : ℝ) (h : ℕ)
    (hε : 0 < ε) (hεhalf : ε < 1/2) (hC : 0 < C)
    (hout : ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi →
      actualPlanarCircleRatio P (xCritical*(1-ε)) θ ≤ C*Real.sqrt ε) :
    IntegrableOn (fun θ : ℝ => actualPlanarCircleRatio P (xCritical*(1-ε)) θ^h)
      {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi} ∧
    Real.sqrt (h:ℝ)/ε*
      (∫ θ in {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi},
        actualPlanarCircleRatio P (xCritical*(1-ε)) θ^h) ≤
      2*Real.pi*Real.sqrt (h:ℝ)*C^h*Real.rpow ε ((h:ℝ)/2-1) := by
  let x : ℝ := xCritical*(1-ε)
  let E : Set ℝ := {θ : ℝ | δ ≤ |θ| ∧ |θ| ≤ Real.pi}
  have hx : x ∈ Ioo (0:ℝ) xCritical := by
    constructor
    · exact mul_pos xCritical_pos_parameter (by linarith)
    · dsimp [x]
      nlinarith [mul_pos xCritical_pos_parameter hε]
  have hsub : E ⊆ Icc (-Real.pi) Real.pi := fun θ hθ => abs_le.mp hθ.2
  have hclosed : IsClosed E := (isClosed_le continuous_const continuous_abs).inter
    (isClosed_le continuous_abs continuous_const)
  have hcompact : IsCompact E := isCompact_Icc.of_isClosed_subset hclosed hsub
  have hcf : Continuous (fun θ : ℝ => actualPlanarCircleRatio P x θ^h) :=
    (((PositiveConvolution.universalV_circle_continuous P x hx).div_const _).norm.pow h)
  have hi : IntegrableOn (fun θ : ℝ => actualPlanarCircleRatio P x θ^h) E :=
    hcf.continuousOn.integrableOn_compact hcompact
  have hconst : IntegrableOn (fun _ : ℝ => (C*Real.sqrt ε)^h) E :=
    integrableOn_const hcompact.measure_ne_top
  have hI : (∫ θ in E, actualPlanarCircleRatio P x θ^h) ≤
      volume.real E*(C*Real.sqrt ε)^h := by
    calc
      _ ≤ ∫ _ in E, (C*Real.sqrt ε)^h := setIntegral_mono_on hi hconst hclosed.measurableSet
        (fun θ hθ => pow_le_pow_left₀ (norm_nonneg _) (hout θ hθ.1 hθ.2) h)
      _ = _ := by rw [setIntegral_const,smul_eq_mul]
  have hmeasure : volume.real E ≤ 2*Real.pi := by
    have hm := measureReal_mono (μ := volume) hsub (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    have he : Real.pi- -Real.pi = 2*Real.pi := by ring
    simpa only [Measure.real,Real.volume_Icc,he,ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 2*Real.pi)] using hm
  refine ⟨hi,?_⟩
  calc
    _ ≤ Real.sqrt (h:ℝ)/ε*(2*Real.pi*(C*Real.sqrt ε)^h) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (Real.sqrt_nonneg _) hε.le)
      exact hI.trans (mul_le_mul_of_nonneg_right hmeasure (pow_nonneg (by positivity) _))
    _ = 2*Real.pi*Real.sqrt (h:ℝ)*((C*Real.sqrt ε)^h/ε) := by ring
    _ = _ := by
      rw [←critical_outer_power_identity C ε h hε]
      ring

end WP.Analysis.V5
