import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.ChartGreen
import Papers.WP.Proof.Spectral.NormalWeakH1.DensityProof

/-! The exact compact conformal Green identity on the original weighted measured surface. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff Manifold

namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry WP.V5.Spectral.NetLowCount

variable (X : ProperPointedMeasured) [CompactSpace X] (G : ConformalRealization X)

omit [CompactSpace X] in
private theorem gradient_pair_finsetSum (s : Finset ℕ) (u : ℕ → X → ℝ) (g : X → ℝ)
    (hs : ∀ i ∈ s, IsSmoothRealFunction X G (u i)) (p : X) :
    gradientPairDensity X G (fun q ↦ ∑ i ∈ s, u i q) g p =
      ∑ i ∈ s, gradientPairDensity X G (u i) g p := by
  let _ := G.charts
  let j := chartIndex G.atlas p
  let e := G.atlas.chart j
  let z := e p
  let v (i : ℕ) (x : ℂ) := u i (e.symm x)
  let w := pointWeight G.weight p
  have hz : z ∈ e.target := e.map_source (chartIndex_mem G.atlas p)
  have hD (i : ℕ) (hi : i ∈ s) : HasFDerivAt (v i) (fderiv ℝ (v i) z) z :=
    (((hs i hi).2 j z hz).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt
      (by simp) |>.hasFDerivAt
  let a := realChartDerivative X G g j z 1
  let b := realChartDerivative X G g j z Complex.I
  change (fderiv ℝ (fun x ↦ ∑ i ∈ s, v i x) z 1 * a +
      fderiv ℝ (fun x ↦ ∑ i ∈ s, v i x) z Complex.I * b) / w =
    ∑ i ∈ s, (fderiv ℝ (v i) z 1 * a + fderiv ℝ (v i) z Complex.I * b) / w
  rw [(HasFDerivAt.fun_sum hD).fderiv, _root_.sum_apply, _root_.sum_apply,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]

/-- Green's identity on the given compact conformal surface, with the
frozen metric weight, normal gradient and computed area. -/
theorem compact_conformal_green_proved : CompactConformalGreenTarget := by
  intro M _ W f g hf hg
  let _ := W.charts
  let _ := W.analytic
  classical
  let U i := (W.atlas.chart i).source
  obtain ⟨s, ρ, hρU, _, hρSum⟩ := exists_finite_real_smooth_chart_partition
    U (fun i ↦ (W.atlas.chart i).open_source) W.atlas.cover
  let u (i : ℕ) (p : M) := ρ i p * f p
  have hsum : (fun p ↦ ∑ i ∈ s, u i p) = f := by
    funext p
    simp only [u, ← Finset.sum_mul, hρSum p, one_mul]
  have hSmooth (i : ℕ) : IsSmoothRealFunction M W (u i) := by
    have hρ := smooth_real_function_of_contMDiff M W (ρ i).contMDiff
    exact ⟨hρ.1.mul hf.1, fun j ↦ (hρ.2 j).mul (hf.2 j)⟩
  have hLocal (i : ℕ) :
      (∫ p, u i p * positiveLaplacianValue M W g p ∂M.measure) =
      ∫ p, gradientPairDensity M W (u i) g p ∂M.measure :=
    normal_chart_green M W (hSmooth i) hg i (tsupport_mul_subset_left.trans (hρU i))
  have hContinuous := normal_positiveLaplacian_continuous M W hg
  have hInt (h : M → ℝ) (hc : Continuous h) : Integrable h M.measure :=
    hc.integrable_of_hasCompactSupport (isClosed_tsupport h).isCompact
  refine ⟨hInt _ (normal_gradientPair_continuous M W hf hg), hInt _ (hf.1.mul hContinuous), ?_⟩
  calc
    _ = ∫ p, ∑ i ∈ s, gradientPairDensity M W (u i) g p ∂M.measure := by
      apply integral_congr_ae
      exact ae_of_all _ (fun p ↦ (hsum ▸ gradient_pair_finsetSum M W s u g (fun i _ ↦ hSmooth i) p))
    _ = ∑ i ∈ s, ∫ p, gradientPairDensity M W (u i) g p ∂M.measure :=
      integral_finsetSum s (fun i _ ↦ hInt _ (normal_gradientPair_continuous M W (hSmooth i) hg))
    _ = ∑ i ∈ s, ∫ p, u i p * positiveLaplacianValue M W g p ∂M.measure :=
      Finset.sum_congr rfl (fun i _ ↦ (hLocal i).symm)
    _ = ∫ p, ∑ i ∈ s, u i p * positiveLaplacianValue M W g p ∂M.measure :=
      (integral_finsetSum s (fun i _ ↦ hInt _ ((hSmooth i).1.mul hContinuous))).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro p
      change (∑ i ∈ s, u i p * positiveLaplacianValue M W g p) =
        f p * positiveLaplacianValue M W g p
      rw [← Finset.sum_mul, congrFun hsum p]

end WP.V5.Spectral.NormalWeakH1
