import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.OriginalShortReturn
import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.OriginalExponentialMultiplicity
import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.OriginalVolumeComparison

/-! Translating an original collision into the short simple loop used to
read the original compact volume bound. -/

noncomputable section
set_option autoImplicit false
open Function MeasureTheory Metric Set
open scoped ENNReal Manifold InnerProductSpace

namespace WP.V5.Geometry.ConformalNormal.VolumeInjectivity

open WP.V5.MeasuredGeometry MetricConstruction

/-- The original comparison follows from distinct short iterates of the
true simple geodesic returns. Collision shortening and the propagation of
the resulting velocity preimages to the whole actual ball are internal. -/
theorem cgtRadiusBound_le_original_injectivityRadius_of_simple_loop_preimages
    (X : ProperPointedMeasured) [CompactSpace X] (G : SmoothRealization X)
    {K r v : ℝ} (hK : 0 < K) (hr : 0 < r) (hv : 0 < v) (hSmall : 8 * r * Real.sqrt K < Real.pi)
    (hCurv : letI := G.charts; ∀ q, |gaussianCurvature G.weight q| ≤ K)
    (p : X) (hVolume : ENNReal.ofReal v ≤ X.measure (ball p r))
    (hIter : letI := G.charts
      ∀ {l : ℝ} {u : ℂ} {γ : ℝ → X}, 0 < l →
        InitialGeodesic G.weight p u γ → γ 1 = p →
        curveLength G.weight γ = ENNReal.ofReal (2 * l) → InjOn γ (Ico 0 1) →
        ∀ N : ℕ, (N : ℝ) * (2 * l) < r →
          ∃ x : Fin N → ℂ, Injective x ∧
            (∀ j, x j ∈ (tangentBall G.weight p r : Set ℂ)) ∧
              ∀ j, exponential G.weight p (x j) = p) :
    letI := G.charts
    ENNReal.ofReal (cgtRadiusBound K r v) ≤ injectivityRadius G.weight p := by
  classical
  let _ := G.charts
  let _ := G.analytic
  let w := G.weight
  let m := Real.sqrt (pointWeight w p)
  let b := cgtRadiusBound K r v
  have hm : 0 < m := Real.sqrt_pos.mpr (pointWeight_pos w p)
  have hR : 0 < 2 * r := by positivity
  have hD : 0 < negativeModelDiskArea K (2 * r) := negativeModelDiskArea_positive hK hR
  have hbLe : b ≤ r / 2 := by
    unfold b cgtRadiusBound
    apply div_le_self (half_pos hr).le
    linarith [div_pos hD hv]
  have hbR : b < 2 * r := by linarith
  have hKr := mul_pos hr (Real.sqrt_pos.mpr hK)
  have hRshort : Real.sqrt K * (2 * r) < Real.pi := by
    nlinarith only [hSmall, hKr]
  have hbSmall := div_lt_div_of_pos_right hbR hm
  have hVel (x : ℂ) (hx : x ∈ ball (0 : ℂ) ((2 * r) / m)) :
      x ∈ (tangentBall w p (2 * r) : Set ℂ) := hx
  have hShort (x : ℂ) (hx : x ∈ ball (0 : ℂ) ((2 * r) / m)) :
      Real.sqrt K * (m * ‖x‖) < Real.pi :=
    (mul_lt_mul_of_pos_left ((mem_tangentBall_iff_physical_norm w p (2 * r) x).mp (hVel x hx))
      (Real.sqrt_pos.mpr hK)).trans hRshort
  have hRadius := original_smoothExponentialRadius w G.smooth p hR
  apply cgtRadiusBound_le_original_injectivityRadius_of_collision_preimages X G hK hr hv
    hSmall hCurv p hVolume
  intro hNot
  have hCollision : ∃ a ∈ (tangentBall w p b : Set ℂ), ∃ c ∈ (tangentBall w p b : Set ℂ),
      exponential w p a = exponential w p c ∧ a ≠ c := by
    by_contra! h
    exact hNot fun a ha c hc hac => h a ha c hc hac
  obtain ⟨a, ha, c, hc, hac, hNe⟩ := hCollision
  change a ∈ ball (0 : ℂ) (b / m) at ha
  change c ∈ ball (0 : ℂ) (b / m) at hc
  have hA : ‖a‖ < b / m := by simpa only [mem_ball, dist_zero_right] using ha
  have hC : ‖c‖ < b / m := by simpa only [mem_ball, dist_zero_right] using hc
  obtain ⟨l, hl, hlb, u, γ, hγ, hReturn, hLen, hSimple⟩ :=
    original_short_return_of_exponential_collision w G.complete_geodesics G.smooth p hbSmall
      (continuous_original_exponential w G.smooth p).continuousOn
      (fun x hx => exists_original_exponential_strict_derivative_equiv w G.smooth
        G.complete_geodesics hK hCurv p x (hShort x hx))
      (fun i x hx hi a => original_exponential_gauss_lemma_of_smooth_radius w
        G.complete_geodesics G.smooth hRadius i a (hVel x hx) hi) hA hC hNe hac
  have hlb' : l < b := by
    change l < m * (b / m) at hlb
    have hCancel : m * (b / m) = b := by field_simp [hm.ne']
    rwa [hCancel] at hlb
  refine ⟨l, hl, hlb', fun N hN q hq => ?_⟩
  obtain ⟨x, hx, hX, hRoot⟩ := hIter hl hγ hReturn hLen hSimple N hN
  exact original_exponential_even_covering_from_preimages X G hK hr hRshort hCurv
    p x hx hX hRoot hq

end WP.V5.Geometry.ConformalNormal.VolumeInjectivity
