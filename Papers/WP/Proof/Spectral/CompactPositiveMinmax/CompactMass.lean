import Math.Analysis.CompactPositiveMinmax.LocalizedCompactOperator
import Papers.WP.Proof.Spectral.CompactPositiveMinmax.ChartCompactness
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set WP.Analysis.CompactMinmax
open scoped ContDiff ENNReal Manifold NNReal

namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry WP.V5.Spectral.NetLowCount

variable (X : ProperPointedMeasured) [CompactSpace X] (G : ConformalRealization X)

private theorem smooth_form_denseRange : DenseRange (compactSmoothForm X G) := by
  intro x
  apply closure_subtype.2
  rw [← range_comp]
  exact x.property

private theorem localized_chart_sub (i : ℕ) (ρ : X → ℝ) (hρ : IsSmoothRealFunction X G ρ)
    (hSup : letI := G.charts; tsupport ρ ⊆ (G.atlas.chart i).source) (u v : compactSmoothFunctions X G) :
    localizedChartLp X G i ρ hρ hSup (u - v) =
      localizedChartLp X G i ρ hρ hSup u - localizedChartLp X G i ρ hρ hSup v := by
  have hEq : localizedChartFunction X G i ρ (u - v) =
      localizedChartFunction X G i ρ u - localizedChartFunction X G i ρ v := by
    funext q
    unfold localizedChartFunction realEuclideanChartMass restrictRealToChart
    simp only [Function.comp_apply, Pi.sub_apply]
    split_ifs <;> simp [mul_sub]
  let hu := localizedChartFunction_memLp X G i ρ hρ hSup u
  let hv := localizedChartFunction_memLp X G i ρ hρ hSup v
  exact ((localizedChartFunction_memLp X G i ρ hρ hSup (u - v)).toLp_congr
    (hu.sub hv) (ae_of_all _ (congrFun hEq))).trans (hu.toLp_sub hv)

private theorem chart_weight_upper (i : ℕ) (ρ : X → ℝ)
    (hSup : letI := G.charts; tsupport ρ ⊆ (G.atlas.chart i).source) :
    letI := G.charts
    ∃ b : ℝ≥0, ∀ z ∈ (G.atlas.chart i) '' tsupport ρ, G.weight.weight i z ≤ b := by
  let _ := G.charts
  let e := G.atlas.chart i
  let K := e '' tsupport ρ
  have hK : IsCompact K := (isClosed_tsupport ρ).isCompact.image_of_continuousOn
    (e.continuousOn.mono hSup)
  have hKT : K ⊆ e.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact e.map_source (hSup hp)
  have hBound : Bornology.IsBounded ((G.weight.weight i) '' K) :=
    (hK.image_of_continuousOn ((G.weight.continuous i).mono hKT)).isBounded
  obtain ⟨r, hr⟩ := hBound.subset_closedBall 0
  refine ⟨⟨max r 0, le_max_right _ _⟩, fun z hz => ?_⟩
  have hzB := hr (mem_image_of_mem (G.weight.weight i) hz)
  exact (le_abs_self _).trans ((by simpa [mem_closedBall, Real.dist_eq] using hzB :
    |G.weight.weight i z| ≤ r).trans (le_max_left _ _))

/-- Compactness of the actual mass embedding follows from the precompact
pieces of a finite smooth partition on the actual original charts. -/
theorem compactNormalMass_isCompactOperator : IsCompactOperator (compactNormalMass X G) := by
  let _ := G.charts
  let _ := G.analytic
  classical
  let U (i : ℕ) := (G.atlas.chart i).source
  obtain ⟨s, ρ, hρSup, _, hρSum⟩ := exists_finite_real_smooth_chart_partition
    U (fun i => (G.atlas.chart i).open_source) G.atlas.cover
  let hρ (i : ℕ) := smooth_real_function_of_contMDiff X G (ρ i).contMDiff
  let I := ↥s
  let D := {u : compactSmoothFunctions X G // ‖compactSmoothForm X G u‖ < 2}
  let mass (u : D) := compactNormalMass X G (compactSmoothForm X G u.val)
  let chart (i : I) (u : D) := localizedChartLp X G i.val (ρ i.val) (hρ i.val) (hρSup i.val) u.val
  choose b hb using fun i => chart_weight_upper X G i (ρ i) (hρSup i)
  let w (i : I) : ℝ≥0 := NNReal.sqrt (b i.val)
  have hChart (i : I) : TotallyBounded (range (chart i)) := by
    apply (totallyBounded_localized_chart_mass X G i.val (ρ i.val) (hρ i.val) (hρSup i.val)).subset
    rintro _ ⟨u, rfl⟩
    exact ⟨u.val, u.property, rfl⟩
  let L : C(X, ℝ) →L[ℝ] SurfaceL2 X := ContinuousMap.toLp 2 X.measure ℝ
  have hControl (u v : D) : dist (mass u) (mass v) ≤ ∑ i : I, (w i : ℝ) * dist (chart i u) (chart i v) := by
    let a : compactSmoothFunctions X G := u.val - v.val
    let p (i : ℕ) := localizedSmoothFunction X G (ρ i) (hρ i) a
    let F (i : I) : C(X, ℝ) := ⟨(p i.val).val, (p i.val).property.1⟩
    have hSum : (∑ i : I, F i) = ⟨a.val, a.property.1⟩ := by
      apply ContinuousMap.ext
      intro x
      rw [ContinuousMap.sum_apply]
      change (∑ i : I, ρ i.val x * a.val x) = a.val x
      rw [← Finset.sum_mul, Finset.sum_coe_sort (s := s) (f := fun i => ρ i x),
        hρSum x, one_mul]
    have hLoc (i : I) : ‖L (F i)‖ ≤ (w i : ℝ) * ‖chart i u - chart i v‖ := by
      have hSupport : tsupport (p i.val).val ⊆ tsupport (ρ i.val) := tsupport_mul_subset_left
      have hK : (G.atlas.chart i.val) '' tsupport (p i.val).val ⊆
          (G.atlas.chart i.val) '' tsupport (ρ i.val) := image_mono hSupport
      have hComp := (real_euclidean_chart_mass_compare X G i.val (p i.val).property
        (hSupport.trans (hρSup i.val)) hK (a := 0) (fun z hz => by
          obtain ⟨x, hx, rfl⟩ := hz
          exact (G.weight.positive i.val _ ((G.atlas.chart i.val).map_source (hρSup i.val hx))).le)
        (hb i.val)).2
      have hSqW : (w i : ℝ) ^ 2 = (b i.val : ℝ) := by
        change (NNReal.sqrt (b i.val) : ℝ) ^ 2 = (b i.val : ℝ)
        rw [← NNReal.coe_pow, NNReal.sq_sqrt]
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (w i).coe_nonneg (norm_nonneg _))).mp
      rw [mul_pow, hSqW, show chart i u - chart i v = localizedChartLp X G i.val (ρ i.val)
        (hρ i.val) (hρSup i.val) a from (localized_chart_sub X G i.val (ρ i.val) (hρ i.val)
          (hρSup i.val) u.val v.val).symm]
      rw [show L (F i) = (compact_smooth_memLp X G (p i.val).property).toLp (p i.val).val from rfl,
        realL2_norm_sq_eq_integral, localizedChartLp, realL2_norm_sq_eq_integral]
      exact hComp
    have hEq : mass u - mass v = ∑ i : I, L (F i) := by
      rw [← map_sum, hSum]
      exact (map_sub L (⟨u.val.val, u.val.property.1⟩ : C(X, ℝ)) ⟨v.val.val, v.val.property.1⟩).symm
    simp only [dist_eq_norm, hEq]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hLoc i)
  have hMass := totallyBounded_of_finite_local_masses mass chart w hChart hControl
  refine compactOperator_of_dense_ball_mass (compactNormalMass X G) (compactSmoothForm X G)
    (smooth_form_denseRange X G) (r := 2) (by norm_num) (hMass.subset ?_)
  rintro _ ⟨p, ⟨hp, ⟨u, rfl⟩⟩, rfl⟩
  exact ⟨⟨u, by simpa [mem_ball, dist_zero_right] using hp⟩, rfl⟩

end WP.V5.Spectral.NormalWeakH1
