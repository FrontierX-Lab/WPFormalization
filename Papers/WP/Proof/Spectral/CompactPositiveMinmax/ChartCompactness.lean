import Papers.WP.Proof.Spectral.CompactPositiveMinmax.ChartMass
import Math.Analysis.CompactPositiveMinmax.LocalCompactMass
import Mathlib.Topology.Order.Compact

noncomputable section
set_option autoImplicit false
open MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold
open WP.Analysis.CompactMinmax

namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry WP.V5.Spectral.NetLowCount

variable (X : ProperPointedMeasured) [CompactSpace X] (G : ConformalRealization X)

def localizedSmoothFunction (ρ : X → ℝ) (hρ : IsSmoothRealFunction X G ρ)
    (u : compactSmoothFunctions X G) : compactSmoothFunctions X G :=
  ⟨ρ * u.val, ⟨hρ.1.mul u.property.1, fun i => (hρ.2 i).mul (u.property.2 i)⟩⟩

def localizedChartFunction (i : ℕ) (ρ : X → ℝ) (u : compactSmoothFunctions X G) :
    EuclideanSpace ℝ (Fin 2) → ℝ := realEuclideanChartMass X G i (ρ * u.val)

theorem localizedChartFunction_memLp (i : ℕ) (ρ : X → ℝ) (hρ : IsSmoothRealFunction X G ρ)
    (hSup : letI := G.charts; tsupport ρ ⊆ (G.atlas.chart i).source) (u : compactSmoothFunctions X G) :
    MemLp (localizedChartFunction X G i ρ u) 2 volume := by
  let v := localizedSmoothFunction X G ρ hρ u
  have hv := real_euclidean_chart_mass_and_gradient X G i v.property (tsupport_mul_subset_left.trans hSup)
  exact hv.1.continuous.memLp_of_hasCompactSupport hv.2.1

def localizedChartLp (i : ℕ) (ρ : X → ℝ) (hρ : IsSmoothRealFunction X G ρ)
    (hSup : letI := G.charts; tsupport ρ ⊆ (G.atlas.chart i).source) (u : compactSmoothFunctions X G) : EucL2 2 :=
  (localizedChartFunction_memLp X G i ρ hρ hSup u).toLp _

private theorem compact_nonnegative_bound {f : X → ℝ} (hf : Continuous f) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ p, f p ≤ b := by
  have hBound : Bornology.IsBounded (f '' (univ : Set X)) := (isCompact_univ.image hf).isBounded
  obtain ⟨r, hr⟩ := hBound.subset_closedBall 0
  refine ⟨max r 0, le_max_right _ _, fun p => ?_⟩
  have hp := hr (mem_image_of_mem f (mem_univ p))
  exact (le_abs_self _).trans ((by simpa [mem_closedBall, Real.dist_eq] using hp : |f p| ≤ r).trans
    (le_max_left _ _))

/-- Every original fixed smooth cutoff has precompact unweighted chart
masses on the actual smooth form ball. The support, mass and derivative
bounds all come from the same actual chart and exact form energy. -/
theorem totallyBounded_localized_chart_mass (i : ℕ) (ρ : X → ℝ) (hρ : IsSmoothRealFunction X G ρ)
    (hSup : letI := G.charts; tsupport ρ ⊆ (G.atlas.chart i).source) :
    TotallyBounded ((localizedChartLp X G i ρ hρ hSup) ''
      {u | ‖compactSmoothForm X G u‖ < 2}) := by
  let _ := G.charts
  classical
  let e := G.atlas.chart i
  let K := e '' tsupport ρ
  let T := Complex.orthonormalBasisOneI.repr.symm
  have hK : IsCompact K := (isClosed_tsupport ρ).isCompact.image_of_continuousOn
    (e.continuousOn.mono hSup)
  have hKT : K ⊆ e.target := by
    rintro _ ⟨p, hp, rfl⟩
    exact e.map_source (hSup hp)
  have hK' : IsCompact (T ⁻¹' K) := T.toHomeomorph.isCompact_preimage.mpr hK
  obtain ⟨R, hR⟩ := hK'.isBounded.subset_closedBall 0
  obtain ⟨a, ha, hWeight⟩ := hK.exists_forall_le' ((G.weight.continuous i).mono hKT)
    (fun z hz => G.weight.positive i z (hKT hz))
  obtain ⟨A, hA, hρA⟩ := compact_nonnegative_bound X (hρ.1.pow 2)
  obtain ⟨B, hB, hρB⟩ := compact_nonnegative_bound X (normal_gradientPair_continuous X G hρ hρ)
  let M := Real.sqrt (4 * A / a)
  let Λ := Real.sqrt (16 * (A + B))
  have hData (u : compactSmoothFunctions X G) (hu : ‖compactSmoothForm X G u‖ < 2) :
      let f := localizedChartFunction X G i ρ u
      ContDiff ℝ ∞ f ∧ tsupport f ⊆ closedBall 0 R ∧
        (∫ q, (f q) ^ 2) ≤ 4 * A / a ∧ (∫ q, ‖fderiv ℝ f q‖ ^ 2) ≤ 16 * (A + B) := by
    intro f
    let v := localizedSmoothFunction X G ρ hρ u
    have hVS : tsupport v.val ⊆ tsupport ρ := tsupport_mul_subset_left
    have hVT := hVS.trans hSup
    have hVK : e '' tsupport v.val ⊆ K := image_mono hVS
    have hFS := tsupport_restrictRealToChart_subset_image X G i hVT
    obtain ⟨hf, _, _, hFGrad⟩ := real_euclidean_chart_mass_and_gradient X G i v.property hVT
    have hSupp : tsupport f ⊆ closedBall 0 R := by
      change tsupport (restrictRealToChart e v.val ∘ T.toHomeomorph) ⊆ _
      rw [tsupport_comp_eq_preimage]
      exact (preimage_mono (hFS.trans hVK)).trans hR
    have hMassNonneg : 0 ≤ ∫ p, (u.val p) ^ 2 ∂X.measure := integral_nonneg fun _ => sq_nonneg _
    have hGradNonneg : 0 ≤ ∫ p, gradientPairDensity X G u.val u.val p ∂X.measure :=
      integral_nonneg fun _ => gradientPairDensity_self_nonneg X G u.val _
    have hSum : (∫ p, (u.val p) ^ 2 ∂X.measure) +
        (∫ p, gradientPairDensity X G u.val u.val p ∂X.measure) ≤ 4 := by
      rw [← compactSmoothForm_norm_sq]
      nlinarith [norm_nonneg (compactSmoothForm X G u)]
    have hMassU : (∫ p, (u.val p) ^ 2 ∂X.measure) ≤ 4 := by linarith
    have hGradU : (∫ p, gradientPairDensity X G u.val u.val p ∂X.measure) ≤ 4 := by linarith
    have hIntV : Integrable (fun p => (v.val p) ^ 2) X.measure :=
      (v.property.1.pow 2).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
    have hIntU : Integrable (fun p => (u.val p) ^ 2) X.measure :=
      (u.property.1.pow 2).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
    have hIntGradV : Integrable (gradientPairDensity X G v.val v.val) X.measure :=
      (normal_gradientPair_continuous X G v.property v.property).integrable_of_hasCompactSupport
        (isClosed_tsupport _).isCompact
    have hIntGradU : Integrable (gradientPairDensity X G u.val u.val) X.measure :=
      (normal_gradientPair_continuous X G u.property u.property).integrable_of_hasCompactSupport
        (isClosed_tsupport _).isCompact
    have hMassV : (∫ p, (v.val p) ^ 2 ∂X.measure) ≤ 4 * A := by
      calc
        _ ≤ ∫ p, A * (u.val p) ^ 2 ∂X.measure := integral_mono hIntV (hIntU.const_mul A) fun p => by
          change (ρ p * u.val p) ^ 2 ≤ _
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (hρA p) (sq_nonneg _)
        _ ≤ _ := by rw [integral_const_mul, mul_comm 4]; exact mul_le_mul_of_nonneg_left hMassU hA
    have hGradV : (∫ p, gradientPairDensity X G v.val v.val p ∂X.measure) ≤ 8 * (A + B) := by
      calc
        _ ≤ ∫ p, 2 * (A * gradientPairDensity X G u.val u.val p + B * (u.val p) ^ 2) ∂X.measure := by
          refine integral_mono hIntGradV (((hIntGradU.const_mul A).add (hIntU.const_mul B)).const_mul 2)
            (fun p => (gradientPairDensity_product_le X G hρ u.property p).trans ?_)
          rw [mul_comm B]
          exact mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right (hρA p) (gradientPairDensity_self_nonneg X G u.val p))
              (mul_le_mul_of_nonneg_left (hρB p) (sq_nonneg _))) (by norm_num)
        _ ≤ _ := by
          rw [integral_const_mul, integral_add (hIntGradU.const_mul A) (hIntU.const_mul B),
            integral_const_mul, integral_const_mul]
          nlinarith [mul_le_mul_of_nonneg_left hGradU hA, mul_le_mul_of_nonneg_left hMassU hB]
    have hUpper' : ∃ b : ℝ, ∀ z ∈ K, G.weight.weight i z ≤ b := by
      have hBound := (hK.image_of_continuousOn ((G.weight.continuous i).mono hKT)).isBounded
      obtain ⟨r, hr⟩ := hBound.subset_closedBall (0 : ℝ)
      refine ⟨r, fun z hz => (le_abs_self _).trans ?_⟩
      simpa [mem_closedBall, Real.dist_eq] using hr (mem_image_of_mem _ hz)
    obtain ⟨upper, hUpper⟩ := hUpper'
    have hLower := (real_euclidean_chart_mass_compare X G i v.property hVT hVK hWeight hUpper).1
    refine ⟨hf, hSupp, (le_div_iff₀ ha).2 ?_, ?_⟩
    · exact (mul_comm _ _).le.trans (hLower.trans hMassV)
    · exact hFGrad.trans (by linarith)
  apply totallyBounded_of_smooth_chart_energy _ (R := R) (M := M) (Λ := Λ) (Real.sqrt_nonneg _)
  · rintro _ ⟨u, hu, rfl⟩
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (by
      let hLp := localizedChartFunction_memLp X G i ρ hρ hSup u
      change ‖hLp.toLp _‖ ^ 2 ≤ _
      rw [realL2_norm_sq_eq_integral hLp]
      exact (hData u hu).2.2.1)
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hSmooth, hSupport, _, hEnergy⟩ := hData u hu
    refine ⟨localizedChartFunction X G i ρ u, hSmooth.of_le (by simp), hSupport,
      (localizedChartFunction_memLp X G i ρ hρ hSup u).coeFn_toLp.symm, ?_⟩
    rw [Real.sq_sqrt (by positivity)]
    exact hEnergy

end WP.V5.Spectral.NormalWeakH1
