import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalMeasurePushforward
import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.NormalEnergyComparison
import Math.Analysis.EuclideanDisk.WeightedEuclideanDiskPoincare
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Uniform volume and the same-ball Poincaré inequality on the original
compact conformal realization, with no new assumptions on its geometry. -/

noncomputable section
set_option autoImplicit false
open Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace WP.V5.Spectral.NetLowCount

open WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.MeasuredGeometry

set_option maxHeartbeats 1500000 in
-- The weighted Euclidean result and the original ball must use the identical pushforward measure.
/-- The actual ball has uniformly comparable area and satisfies the actual
same-ball Poincaré inequality within the original normal and curvature scales. -/
theorem original_uniform_ball_at_normal_radius
    (X : ProperPointedMeasured) [CompactSpace X] (G : SmoothRealization X)
    (p : X) {r K : ℝ} {a : ℝ≥0} (ha : 0 < a)
    (h : letI := G.charts; IsNormalRadius G.weight p r)
    (har : (a : ℝ) < r) (hK : 0 ≤ K) (hSmall : K * (a : ℝ) ^ 2 ≤ 1 / 4)
    (hCurvature : ∀ i z, letI := G.charts
      z ∈ (G.atlas.chart i).target → |localCurvature G.weight i z| ≤ K) :
    ENNReal.ofReal ((Real.pi / 2) * (a : ℝ) ^ 2) ≤ X.measure (ball p (a : ℝ)) ∧
    X.measure (ball p (a : ℝ)) ≤ ENNReal.ofReal ((3 / 2 * Real.pi) * (a : ℝ) ^ 2) ∧
    ∀ f : C(X, ℝ), IsSmoothRealFunction X G.toConformalRealization f →
      Integrable (gradientPairDensity X G.toConformalRealization f f) X.measure ∧
      (∫ q in ball p (a : ℝ), (f q - ballMean X.measure a p f) ^ 2 ∂X.measure) ≤
        108 * (a : ℝ) ^ 2 *
          ∫ q in ball p (a : ℝ),
            gradientPairDensity X G.toConformalRealization f f q ∂X.measure := by
  classical
  let _ := G.charts
  let _ := G.analytic
  let w := G.weight
  let E := exponential w p
  let m := pointWeight w p
  let ρ := (a : ℝ) / Real.sqrt m
  let S : Set ℂ := tangentBall w p a
  let V := ball p (a : ℝ)
  have hm : 0 < m := pointWeight_pos w p
  have hρ : 0 < ρ := div_pos ha (Real.sqrt_pos.mpr hm)
  have hS : MeasurableSet S := (tangentBall w p a).isOpen.measurableSet
  have hV : MeasurableSet V := isOpen_ball.measurableSet
  have hP (x : ℂ) (hx : x ∈ S) : Real.sqrt m * ‖x‖ ≤ (a : ℝ) :=
    ((mem_tangentBall_iff_physical_norm w p a x).mp hx).le
  have hSU : S ⊆ tangentBall w p r := fun x hx ↦
    (mem_tangentBall_iff_physical_norm w p r x).mpr ((hP x hx).trans_lt har)
  obtain ⟨B, hBm, hMaps, _, hInv, hLow, hHigh⟩ :=
    exists_original_normal_measure_pushforward X G p h ha har hK hSmall hCurvature
  have hInverse (q : X) (hq : q ∈ V) : E (B q) = q := hInv hq
  let ν := Measure.map B (X.measure.restrict V)
  change ENNReal.ofReal (m / 2) • volume.restrict S ≤ ν at hLow
  change ν ≤ ENNReal.ofReal (3 / 2 * m) • volume.restrict S at hHigh
  have hMass : ν univ = X.measure V := by
    rw [show ν = Measure.map B (X.measure.restrict V) from rfl,
      Measure.map_apply hBm MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  have hVolume : volume S = ENNReal.ofReal (ρ ^ 2 * Real.pi) := by
    change volume (ball (0 : ℂ) ρ) = _
    rw [Complex.volume_ball, ← ENNReal.ofReal_pow hρ.le, ← ENNReal.ofReal_coe_nnreal,
      NNReal.coe_real_pi, ← ENNReal.ofReal_mul (sq_nonneg ρ)]
  have hScale : ρ ^ 2 = (a : ℝ) ^ 2 / m := by
    rw [show ρ = (a : ℝ) / Real.sqrt m from rfl, div_pow, Real.sq_sqrt hm.le]
  have hLoA : ENNReal.ofReal (m / 2) * volume S =
      ENNReal.ofReal ((Real.pi / 2) * (a : ℝ) ^ 2) := by
    rw [hVolume, ← ENNReal.ofReal_mul (by positivity), hScale]
    congr 1
    field_simp [hm.ne']
  have hHiA : ENNReal.ofReal (3 / 2 * m) * volume S =
      ENNReal.ofReal ((3 / 2 * Real.pi) * (a : ℝ) ^ 2) := by
    rw [hVolume, ← ENNReal.ofReal_mul (by positivity), hScale]
    congr 1
    field_simp [hm.ne']
  have hVolLo : ENNReal.ofReal ((Real.pi / 2) * (a : ℝ) ^ 2) ≤ ν univ := by
    simpa only [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hLoA] using hLow univ
  have hVolHi : ν univ ≤ ENNReal.ofReal ((3 / 2 * Real.pi) * (a : ℝ) ^ 2) := by
    simpa only [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hHiA] using hHigh univ
  have hFin : ν univ < (⊤ : ℝ≥0∞) := hVolHi.trans_lt ENNReal.ofReal_lt_top
  let _ : IsFiniteMeasure ν := ⟨hFin⟩
  have hPos : 0 < ν.real univ := by
    apply ENNReal.toReal_pos _ hFin.ne
    exact ((ENNReal.ofReal_pos.mpr (by positivity [Real.pi_pos])).trans_le hVolLo).ne'
  refine ⟨hMass ▸ hVolLo, hMass ▸ hVolHi, fun f hf ↦ ?_⟩
  let g := gradientPairDensity X G.toConformalRealization f f
  have hg : Integrable g X.measure :=
    WP.V5.Spectral.NormalWeakH1.normal_gradientPair_integrable X G.toConformalRealization hf hf
  refine ⟨hg, ?_⟩
  obtain ⟨F, hF, hLocal⟩ := exists_original_normal_pullback_extension X G p hf h ha har
  let E' := S.piecewise E (fun _ ↦ p)
  let e := g ∘ E'
  have hE'm : Measurable E' :=
    (((contMDiffOn_original_exponential w h).continuousOn.mono hSU).measurable_piecewise
      continuousOn_const hS)
  have heM : Measurable e :=
    (WP.V5.Spectral.NormalWeakH1.normal_gradientPair_continuous X G.toConformalRealization
      hf hf).measurable.comp hE'm
  have he0 (x : ℂ) : 0 ≤ e x := gradientPairDensity_self_nonneg X G.toConformalRealization f _
  have hPoint (x : ℂ) (hx : x ∈ S) : ‖fderiv ℝ F x‖ ^ 2 ≤ (9 / 4 * m) * e x := by
    have hEq : e x = g (E x) := congrArg g (piecewise_eq_of_mem _ _ _ hx)
    rw [(hLocal x hx).fderiv_eq, hEq]
    exact original_normal_pullback_energy_le X G p hf h ha.le har hK hSmall hCurvature (hP x hx)
  have heComp : e ∘ B =ᵐ[X.measure.restrict V] g := by
    filter_upwards [ae_restrict_mem hV] with q hq
    change g (E' (B q)) = g q
    rw [show E' (B q) = E (B q) from piecewise_eq_of_mem _ _ _ (hMaps hq), hInverse q hq]
  have he : Integrable e ν :=
    (integrable_map_measure heM.aestronglyMeasurable hBm.aemeasurable).2
      (hg.integrableOn.congr heComp.symm)
  have heInt : (∫ x, e x ∂ν) = ∫ q in V, g q ∂X.measure :=
    (integral_map hBm.aemeasurable heM.aestronglyMeasurable).trans (integral_congr_ae heComp)
  have hFComp : F ∘ B =ᵐ[X.measure.restrict V] (f : X → ℝ) := by
    filter_upwards [ae_restrict_mem hV] with q hq
    change F (B q) = f q
    have hEq := (hLocal (B q) (hMaps hq)).self_of_nhds
    change F (B q) = f (E (B q)) at hEq
    rw [hInverse q hq] at hEq
    exact hEq
  have hFInt : (∫ x, F x ∂ν) = ∫ q in V, f q ∂X.measure :=
    (integral_map hBm.aemeasurable hF.continuous.aestronglyMeasurable).trans
      (integral_congr_ae hFComp)
  have hMean : (ν.real univ)⁻¹ * (∫ x, F x ∂ν) = ballMean X.measure a p f := by
    rw [hFInt, measureReal_def, hMass]
    rfl
  have hDisk := WP.Analysis.weighted_euclidean_disk_poincare hρ hPos
    (show 0 < m / 2 by positivity) (show 0 ≤ 3 / 2 * m by positivity)
    (show 0 ≤ 9 / 4 * m by positivity) hLow hHigh F hF e he he0 hPoint
  have hVar : (∫ x, (F x - ballMean X.measure a p f) ^ 2 ∂ν) =
      ∫ q in V, (f q - ballMean X.measure a p f) ^ 2 ∂X.measure := by
    have hCont : Continuous (fun x : ℂ ↦ (F x - ballMean X.measure a p f) ^ 2) :=
      (hF.continuous.sub continuous_const).pow 2
    rw [integral_map (μ := X.measure.restrict V) hBm.aemeasurable hCont.aestronglyMeasurable]
    exact integral_congr_ae (hFComp.mono fun q hq ↦ by
      change (F (B q) - ballMean X.measure a p f) ^ 2 =
        (f q - ballMean X.measure a p f) ^ 2
      rw [show F (B q) = f q from hq])
  have hConst : 16 * (3 / 2 * m) * (9 / 4 * m) / (m / 2) * ρ ^ 2 =
      108 * (a : ℝ) ^ 2 := by
    rw [hScale]
    field_simp [hm.ne']
    ring
  rwa [hMean, hVar, heInt, hConst] at hDisk

/-- The exact original uniform local-analysis target. -/
theorem uniform_local_analysis_proved : UniformLocalAnalysisTarget := by
  intro K eps hK hEps
  let q := Real.sqrt (K + 1)
  have hq : 0 < q := Real.sqrt_pos.mpr (by linarith)
  let δ := min (eps / 10) ((10 * q)⁻¹)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  let r : ℝ≥0 := ⟨δ, hδ.le⟩
  have hr : (0 : ℝ≥0) < r := hδ
  have hr₀ : (r : ℝ) ≤ eps / 10 := min_le_left _ _
  have hr₁ : (r : ℝ) ≤ (10 * q)⁻¹ := min_le_right _ _
  have hRadius : 5 * (r : ℝ) < eps := by linarith
  refine ⟨r, Real.pi / 2, 3 / 2 * Real.pi, 108, hr,
    by positivity [Real.pi_pos], by positivity [Real.pi_pos], by norm_num, hRadius, ?_⟩
  intro X _ _ G hCurv hInj a ha haR p
  let _ := G.charts
  let _ := G.analytic
  obtain ⟨r₀, hr₀, hNormal⟩ := exists_original_normal_radius_gt G.weight p hInj
  have haR' : (a : ℝ) ≤ 5 * (r : ℝ) := by exact_mod_cast haR
  have har₀ : (a : ℝ) < r₀ := (haR'.trans_lt hRadius).trans hr₀
  have hScaled : (a : ℝ) * q ≤ 1 / 2 := by
    apply (le_div_iff₀ hq).mp
    calc
      (a : ℝ) ≤ 5 * (r : ℝ) := haR'
      _ ≤ 5 * (10 * q)⁻¹ := mul_le_mul_of_nonneg_left hr₁ (by norm_num)
      _ = (1 / 2) / q := by field_simp [hq.ne']; ring
  have hSmall : K * (a : ℝ) ^ 2 ≤ 1 / 4 := by
    have hSq := (sq_le_sq₀ (mul_nonneg a.coe_nonneg hq.le) (show (0 : ℝ) ≤ 1 / 2 by norm_num)).mpr
      hScaled
    rw [mul_pow, show q ^ 2 = K + 1 from Real.sq_sqrt (by linarith)] at hSq
    nlinarith only [hSq, sq_nonneg (a : ℝ)]
  exact original_uniform_ball_at_normal_radius X G p ha hNormal har₀ hK hSmall hCurv

end WP.V5.Spectral.NetLowCount
