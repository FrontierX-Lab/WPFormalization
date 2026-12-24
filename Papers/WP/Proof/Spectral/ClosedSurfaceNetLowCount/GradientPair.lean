import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.NormalAnalysis
import Papers.WP.Proof.Spectral.NormalWeakH1.ChartMeasure

/-! The original weighted gradient pairing is continuous and integrable on the compact carrier. -/

noncomputable section
set_option autoImplicit false
open Complex Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry WP.V5.Spectral.NetLowCount

private theorem overlap_pair_factor (L M : ℂ →L[ℝ] ℝ) (a : ℂ) :
    L a * M a + L (a * I) * M (a * I) =
      ‖a‖ ^ 2 * (L 1 * M 1 + L I * M I) := by
  have h := real_covector_mul_norm_sq (L + M) a
  simp only [add_apply] at h
  linear_combination (h - real_covector_mul_norm_sq L a - real_covector_mul_norm_sq M a) / 2

variable (X : ProperPointedMeasured) (G : ConformalRealization X)

/-- Pulling back a function through two charts gives the same germ on their overlap. -/
theorem transition_coordinate_eq (i j : ℕ) (f : X → ℝ)
    {z : ℂ}
    (hz : letI := G.charts; z ∈ ((G.atlas.chart i).symm.trans (G.atlas.chart j)).source) :
    letI := G.charts
    (fun q : ℂ ↦ f ((G.atlas.chart i).symm q)) =ᶠ[𝓝 z]
      ((fun q : ℂ ↦ f ((G.atlas.chart j).symm q)) ∘
        (G.atlas.chart i).symm.trans (G.atlas.chart j)) := by
  let _ := G.charts
  let e := G.atlas.chart i
  let e' := G.atlas.chart j
  let T := e.symm.trans e'
  have hOpen := T.open_source.mem_nhds hz
  filter_upwards [hOpen] with w hw
  change w ∈ T.source at hw
  rw [OpenPartialHomeomorph.trans_source] at hw
  have h : e.symm w ∈ e'.source := hw.2
  change f (e.symm w) = f (e'.symm (e' (e.symm w)))
  rw [e'.left_inv h]

/-- Positive atlas weights force the transition Jacobian to be nonzero. -/
theorem overlap_jacobian_ne_zero (i j : ℕ) {z : ℂ}
    (hz : letI := G.charts; z ∈ ((G.atlas.chart i).symm.trans (G.atlas.chart j)).source) :
    letI := G.charts
    ‖deriv ((G.atlas.chart i).symm.trans (G.atlas.chart j)) z‖ ^ 2 ≠ 0 := by
  let _ := G.charts
  let e := G.atlas.chart i
  let e' := G.atlas.chart j
  let T := e.symm.trans e'
  have hInside : z ∈ T.source := hz
  rw [OpenPartialHomeomorph.trans_source] at hInside
  have hz₁ : z ∈ e.target := hInside.1
  have hw := G.weight.transition i j z hz
  change G.weight.weight i z = G.weight.weight j (T z) * ‖deriv T z‖ ^ 2 at hw
  intro h0
  rw [h0, mul_zero] at hw
  exact (G.weight.positive i z hz₁).ne' hw

/-- The computed normal gradient pairing can be read in any original chart. -/
theorem gradientPairDensity_in_chart {f g : X → ℝ}
    (hf : IsSmoothRealFunction X G f) (hg : IsSmoothRealFunction X G g)
    (j : ℕ) {p : X} (hp : letI := G.charts; p ∈ (G.atlas.chart j).source) :
    letI := G.charts
    gradientPairDensity X G f g p =
      (realChartDerivative X G f j ((G.atlas.chart j) p) 1 *
          realChartDerivative X G g j ((G.atlas.chart j) p) 1 +
        realChartDerivative X G f j ((G.atlas.chart j) p) I *
          realChartDerivative X G g j ((G.atlas.chart j) p) I) /
        G.weight.weight j ((G.atlas.chart j) p) := by
  let _ := G.charts
  let _ := G.analytic
  let i := chartIndex G.atlas p
  let e := G.atlas.chart i
  let e' := G.atlas.chart j
  let T := e.symm.trans e'
  let z := e p
  have hi : p ∈ e.source := chartIndex_mem G.atlas p
  have hZ : z ∈ T.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨e.map_source hi, by simpa only [mem_preimage, z, e.left_inv hi] using hp⟩
  have hTz : T z = e' p := by
    change e' (e.symm (e p)) = e' p
    rw [e.left_inv hi]
  have hTD := analytic_atlas_transition (G.atlas.mem_atlas i) (G.atlas.mem_atlas j)
  have hAT : DifferentiableAt ℂ T z :=
    ((hTD z hZ).contDiffAt (T.open_source.mem_nhds hZ)).differentiableAt (by simp)
  have hD (u : X → ℝ) (hu : IsSmoothRealFunction X G u) (v : ℂ) :
      realChartDerivative X G u i z v = realChartDerivative X G u j (e' p) (v * deriv T z) := by
    let a := fun w : ℂ ↦ u (e.symm w)
    let b := fun w : ℂ ↦ u (e'.symm w)
    have he' : T z ∈ e'.target := by rw [hTz]; exact e'.map_source hp
    have hb : DifferentiableAt ℝ b (T z) :=
      ((hu.2 j (T z) he').contDiffAt (e'.open_target.mem_nhds he')).differentiableAt (by simp)
    have he := transition_coordinate_eq X G i j u hZ
    change fderiv ℝ a z v = fderiv ℝ b (e' p) (v * deriv T z)
    rw [he.fderiv_eq, fderiv_comp z hb (hAT.restrictScalars ℝ),
      ContinuousLinearMap.comp_apply, hTz, real_fderiv_eq_complex_mul hAT]
    rfl
  let L := fderiv ℝ (fun w : ℂ ↦ f (e'.symm w)) (e' p)
  let M := fderiv ℝ (fun w : ℂ ↦ g (e'.symm w)) (e' p)
  have hw := G.weight.transition i j z hZ
  change G.weight.weight i z = G.weight.weight j (T z) * ‖deriv T z‖ ^ 2 at hw
  rw [hTz] at hw
  change (realChartDerivative X G f i z 1 * realChartDerivative X G g i z 1 +
      realChartDerivative X G f i z I * realChartDerivative X G g i z I) /
      G.weight.weight i z = (L 1 * M 1 + L I * M I) / G.weight.weight j (e' p)
  rw [hD f hf, hD g hg, hD f hf, hD g hg, one_mul, hw, mul_comm I (deriv T z)]
  change (L (deriv T z) * M (deriv T z) + L (deriv T z * I) * M (deriv T z * I)) /
    (G.weight.weight j (e' p) * ‖deriv T z‖ ^ 2) =
      (L 1 * M 1 + L I * M I) / G.weight.weight j (e' p)
  rw [overlap_pair_factor]
  have hJac : ‖deriv T z‖ ≠ 0 := by
    intro hZero
    apply overlap_jacobian_ne_zero X G i j hZ
    change ‖deriv T z‖ ^ 2 = 0
    rw [hZero, zero_pow (by decide : 2 ≠ 0)]
  field_simp [hJac, (G.weight.positive j _ (e'.map_source hp)).ne']

theorem normal_gradientPair_continuous {f g : X → ℝ}
    (hf : IsSmoothRealFunction X G f) (hg : IsSmoothRealFunction X G g) :
    Continuous (gradientPairDensity X G f g) := by
  let _ := G.charts
  rw [continuous_iff_continuousAt]
  intro p
  let j := chartIndex G.atlas p
  let e := G.atlas.chart j
  have hp : p ∈ e.source := chartIndex_mem G.atlas p
  have hLocal (u : X → ℝ) (hu : IsSmoothRealFunction X G u) (v : ℂ) :
      ContinuousOn (fun z ↦ realChartDerivative X G u j z v) e.target :=
    ((hu.2 j).continuousOn_fderiv_of_isOpen e.open_target (by simp)).clm_apply
      continuousOn_const
  have hPair := ((hLocal f hf 1).mul (hLocal g hg 1)).add
    ((hLocal f hf I).mul (hLocal g hg I))
  have hNorm := hPair.div (G.weight.continuous j)
    (fun z hz ↦ (G.weight.positive j z hz).ne')
  have hComp := hNorm.comp e.continuousOn (fun _ hq ↦ e.map_source hq)
  have hGoal := hComp.congr (fun q hq ↦ gradientPairDensity_in_chart X G hf hg j hq)
  exact (hGoal p hp).continuousAt (e.open_source.mem_nhds hp)

/-- The original compact-surface gradient pairing is integrable. -/
theorem normal_gradientPair_integrable [CompactSpace X] {f g : X → ℝ}
    (hf : IsSmoothRealFunction X G f) (hg : IsSmoothRealFunction X G g) :
    Integrable (gradientPairDensity X G f g) X.measure :=
  (normal_gradientPair_continuous X G hf hg).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact

end WP.V5.Spectral.NormalWeakH1
