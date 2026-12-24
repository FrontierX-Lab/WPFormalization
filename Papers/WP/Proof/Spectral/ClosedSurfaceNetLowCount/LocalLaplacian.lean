import Papers.WP.Proof.Spectral.ClosedSurfaceNetLowCount.GradientPair
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.ConformalLaplacian

/-! Chart independence and continuity of the original positive conformal Laplacian. -/
noncomputable section
set_option autoImplicit false
open Complex Filter Function MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace WP.V5.Spectral.NormalWeakH1
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry WP.V5.Spectral.NetLowCount

private theorem real_directional_second {f : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (v : ℂ) :
    fderiv ℝ (fun x ↦ fderiv ℝ f x v) z v = iteratedFDeriv ℝ 2 f z ![v, v] := by
  let A : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h := A.hasFDerivAt.comp z hd.hasFDerivAt
  change fderiv ℝ (A ∘ fderiv ℝ f) z v = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply, iteratedFDeriv_two_apply]
  rfl

theorem euclideanLaplacian_eq_mathlib {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z) :
    euclideanLaplacian f z = Laplacian.laplacian f z := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  unfold euclideanLaplacian
  rw [real_directional_second hf, real_directional_second hf]

private theorem real_laplacian_comp_analytic {f : ℂ → ℝ} {T : ℂ → ℂ} {z : ℂ}
    (hF : ContDiffAt ℝ 2 f (T z)) (hT : AnalyticAt ℂ T z) :
    Laplacian.laplacian (f ∘ T) z = ‖deriv T z‖ ^ 2 * Laplacian.laplacian f (T z) := by
  let L : ℝ →L[ℝ] ℂ := Complex.ofRealCLM
  have hTR : ContDiffAt ℝ 2 T z :=
    (hT.contDiffAt : ContDiffAt ℂ 2 T z).restrict_scalars ℝ
  have hC : ContDiffAt ℝ 2 (f ∘ T) z := hF.comp z hTR
  have hLF : ContDiffAt ℝ 2 (L ∘ f) (T z) := L.contDiff.contDiffAt.comp (T z) hF
  have hL := WP.V5.Stage1.MarkedQuotientTransport.laplacian_comp_analytic
    (L ∘ f) T z hLF hT
  rw [Function.comp_assoc, hC.laplacian_CLM_comp_left (l := L),
    hF.laplacian_CLM_comp_left (l := L), Complex.normSq_eq_norm_sq,
    Complex.real_smul] at hL
  change (Laplacian.laplacian (f ∘ T) z : ℂ) =
    ((‖deriv T z‖ ^ 2 : ℝ) : ℂ) * (Laplacian.laplacian f (T z) : ℂ) at hL
  exact_mod_cast hL

variable (X : ProperPointedMeasured) (G : ConformalRealization X)

/-- The existing normal positive Laplacian can be read in any original chart. -/
theorem positiveLaplacianValue_in_chart {f : X → ℝ} (hf : IsSmoothRealFunction X G f)
    (j : ℕ) {p : X} (hp : letI := G.charts; p ∈ (G.atlas.chart j).source) :
    letI := G.charts
    positiveLaplacianValue X G f p =
      -euclideanLaplacian (fun z ↦ f ((G.atlas.chart j).symm z)) ((G.atlas.chart j) p) /
        G.weight.weight j ((G.atlas.chart j) p) := by
  let _ := G.charts
  let _ := G.analytic
  let i := chartIndex G.atlas p
  let e := G.atlas.chart i
  let e' := G.atlas.chart j
  let T := e.symm.trans e'
  let z := e p
  let a := fun w : ℂ ↦ f (e.symm w)
  let b := fun w : ℂ ↦ f (e'.symm w)
  have hi : p ∈ e.source := chartIndex_mem G.atlas p
  have hZ : z ∈ T.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨e.map_source hi, by simpa only [mem_preimage, z, e.left_inv hi] using hp⟩
  have hTgt : MapsTo T T.source e'.target := by
    intro w hw
    rw [OpenPartialHomeomorph.trans_source] at hw
    exact e'.map_source hw.2
  have hTD := analytic_atlas_transition (G.atlas.mem_atlas i) (G.atlas.mem_atlas j)
  have hAT : AnalyticAt ℂ T z :=
    ((hTD z hZ).contDiffAt (T.open_source.mem_nhds hZ)).analyticAt
  have ha : ContDiffAt ℝ 2 a z := ((hf.2 i).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
    z (e.map_source hi)).contDiffAt (e.open_target.mem_nhds (e.map_source hi))
  have hb : ContDiffOn ℝ 2 b e'.target := (hf.2 j).of_le (by simp)
  have hB : ContDiffAt ℝ 2 b (T z) := (hb _ (hTgt hZ)).contDiffAt
    (e'.open_target.mem_nhds (hTgt hZ))
  have hEq := transition_coordinate_eq X G i j f hZ
  have hLap : euclideanLaplacian a z = ‖deriv T z‖ ^ 2 * euclideanLaplacian b (T z) := by
    rw [euclideanLaplacian_eq_mathlib ha, euclideanLaplacian_eq_mathlib hB,
      (InnerProductSpace.laplacian_congr_nhds hEq).eq_of_nhds]
    exact real_laplacian_comp_analytic hB hAT
  have hTz : T z = e' p := by
    change e' (e.symm (e p)) = e' p
    rw [e.left_inv hi]
  have hw := G.weight.transition i j z hZ
  change G.weight.weight i z = G.weight.weight j (T z) * ‖deriv T z‖ ^ 2 at hw
  change -euclideanLaplacian a z / G.weight.weight i z =
    -euclideanLaplacian b (e' p) / G.weight.weight j (e' p)
  rw [← hTz, hLap, hw]
  have hJac : ‖deriv T z‖ ≠ 0 := by
    intro hZero
    apply overlap_jacobian_ne_zero X G i j hZ
    change ‖deriv T z‖ ^ 2 = 0
    rw [hZero, zero_pow (by decide : 2 ≠ 0)]
  field_simp [hJac, (G.weight.positive j _ (hTgt hZ)).ne']

private theorem euclideanLaplacian_continuousOn {f : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) : ContinuousOn (euclideanLaplacian f) U := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have hDD (v : ℂ) : ContDiffOn ℝ ∞ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ f w v) z v) U :=
    ((hD.clm_apply contDiffOn_const).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  exact ((hDD 1).add (hDD I)).continuousOn

theorem normal_positiveLaplacian_continuous {f : X → ℝ} (hf : IsSmoothRealFunction X G f) :
    Continuous (positiveLaplacianValue X G f) := by
  let _ := G.charts
  rw [continuous_iff_continuousAt]
  intro p
  let j := chartIndex G.atlas p
  let e := G.atlas.chart j
  have hp : p ∈ e.source := chartIndex_mem G.atlas p
  have hLocal : ContinuousOn (fun z ↦ -euclideanLaplacian (fun w ↦ f (e.symm w)) z /
      G.weight.weight j z) e.target :=
    (euclideanLaplacian_continuousOn e.open_target (hf.2 j)).neg.div
      (G.weight.continuous j) (fun z hz ↦ (G.weight.positive j z hz).ne')
  have hComp := hLocal.comp e.continuousOn (fun _ hq ↦ e.map_source hq)
  have hGoal := hComp.congr (fun q hq ↦ positiveLaplacianValue_in_chart X G hf j hq)
  exact (hGoal p hp).continuousAt (e.open_source.mem_nhds hp)

end WP.V5.Spectral.NormalWeakH1
