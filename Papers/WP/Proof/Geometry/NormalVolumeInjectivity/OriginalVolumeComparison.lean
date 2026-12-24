import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.OriginalExponentialArea
import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.OriginalNormalRadius

/-! The original compact CGT radius readout from the multiplicities of
actual short geodesic-loop lifts. -/

noncomputable section
set_option autoImplicit false
open Function MeasureTheory Metric Set
open scoped ENNReal Manifold

namespace WP.V5.Geometry.ConformalNormal.VolumeInjectivity

open WP.V5.MeasuredGeometry MetricConstruction

/-- The sharp model-volume estimate and the original radius definition
turn the multiplicities forced by an original short collision into the
exact comparison lower bound. -/
theorem cgtRadiusBound_le_original_injectivityRadius_of_collision_preimages
    (X : ProperPointedMeasured) [CompactSpace X] (G : SmoothRealization X)
    {K r v : ℝ} (hK : 0 < K) (hr : 0 < r) (hv : 0 < v) (hSmall : 8 * r * Real.sqrt K < Real.pi)
    (hCurv : letI := G.charts; ∀ q, |gaussianCurvature G.weight q| ≤ K)
    (p : X) (hVolume : ENNReal.ofReal v ≤ X.measure (ball p r))
    (hCount : letI := G.charts
      ¬ InjOn (exponential G.weight p) (tangentBall G.weight p (cgtRadiusBound K r v)) →
      ∃ l : ℝ, 0 < l ∧ l < cgtRadiusBound K r v ∧
        ∀ N : ℕ, (N : ℝ) * (2 * l) < r →
          ∀ q ∈ ball p r, ∃ x : Fin N → ℂ, Injective x ∧
            (∀ j, x j ∈ (tangentBall G.weight p (2 * r) : Set ℂ)) ∧
              ∀ j, exponential G.weight p (x j) = q) :
    letI := G.charts
    ENNReal.ofReal (cgtRadiusBound K r v) ≤ injectivityRadius G.weight p := by
  let _ := G.charts
  let _ := G.analytic
  let b := cgtRadiusBound K r v
  have hb : 0 < b := cgtRadiusBound_positive K r v hK hr hv
  have hR : 0 < 2 * r := by positivity
  have hDisk : 0 < negativeModelDiskArea K (2 * r) := negativeModelDiskArea_positive hK hR
  have hbLe : b ≤ r / 2 := by
    unfold b cgtRadiusBound
    apply div_le_self (half_pos hr).le
    linarith [div_pos hDisk hv]
  have hKr : 0 < r * Real.sqrt K := mul_pos hr (Real.sqrt_pos.mpr hK)
  have hRsmall : Real.sqrt K * (2 * r) < Real.pi := by
    nlinarith only [hSmall, hKr]
  have hbR : b ≤ 2 * r := by linarith
  have hbSmall : Real.sqrt K * b < Real.pi :=
    (mul_le_mul_of_nonneg_left hbR (Real.sqrt_nonneg K)).trans_lt hRsmall
  apply le_original_injectivityRadius_of_injective G.weight G.smooth G.complete_geodesics
    hK hb hbSmall hCurv p
  by_contra hInj
  obtain ⟨l, hl, hlb, hPre⟩ := hCount hInj
  have hD (N : ℕ) (hN : (N : ℝ) * (2 * l) < r) :
      (N : ℝ) * v ≤ negativeModelDiskArea K (2 * r) := by
    have hArea := area_mul_le_negativeModelDiskArea_of_original_exponential_preimages G.weight
      G.smooth G.complete_geodesics hK hR hRsmall hCurv p measurableSet_ball N (hPre N hN)
    rw [← G.area_eq] at hArea
    have hLower : (N : ℝ≥0∞) * ENNReal.ofReal v ≤ (N : ℝ≥0∞) * X.measure (ball p r) :=
      mul_le_mul' le_rfl hVolume
    have h := hLower.trans hArea
    apply (ENNReal.ofReal_le_ofReal_iff hDisk.le).mp
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    exact h
  exact (not_le_of_gt hlb) (cgtRadiusBound_le_of_repetition_volumes hK hr hv hl hD)

end WP.V5.Geometry.ConformalNormal.VolumeInjectivity
