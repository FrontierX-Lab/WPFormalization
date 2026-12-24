import Papers.WP.Proof.Spectral.CompactPositiveMinmax.ChartVolume
import Papers.WP.Proof.Spectral.CompactPositiveMinmax.FormLocalEquation
import Math.Analysis.WeakElliptic.ComplexifyRealWeakTests

noncomputable section
set_option autoImplicit false
open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff ENNReal Laplacian Manifold Topology

namespace WP.V5.Spectral.NormalWeakH1
open WP.Analysis.WeakElliptic WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Spectral.NetLowCount

variable (X : ProperPointedMeasured) [CompactSpace X] (W : SmoothRealization X)

/-- The mass of a form eigenvector has a real smooth representative in
any original coordinate chart, solving the original scalar equation. -/
theorem compact_form_mode_in_chart (u : compactNormalFormSpace X W.toConformalRealization) (a : ℝ)
    (hMode : ∀ q : compactNormalFormSpace X W.toConformalRealization,
      ⟪u, q⟫_ℝ = (a + 1) *
        ⟪compactNormalMass X W.toConformalRealization u,
          compactNormalMass X W.toConformalRealization q⟫_ℝ)
    (i : ℕ) (z : ℂ) (hz : letI := W.charts; z ∈ (W.atlas.chart i).target) :
    letI := W.charts
    let e := W.atlas.chart i
    let f (w : ℂ) := compactNormalMass X W.toConformalRealization u (e.symm w)
    ∃ r > 0, ball z r ⊆ e.target ∧ ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧
      g =ᵐ[volume.restrict (ball z r)] f ∧
      EqOn (euclideanLaplacian g) (fun w => -a * W.weight.weight i w * g w) (ball z r) := by
  let _ := W.charts
  let _ := W.analytic
  intro e f
  let V (w : ℂ) := -a * W.weight.weight i w
  have hV : ContinuousOn V e.target := continuousOn_const.mul (W.weight.continuous i)
  have hVC : ContDiffOn ℝ ∞ (fun w => (V w : ℂ)) e.target := by
    apply Complex.ofRealCLM.contDiff.comp_contDiffOn
    exact contDiffOn_const.mul (W.smooth i)
  have hLo (K : Set ℂ) (hK : IsCompact K) (hKT : K ⊆ e.target) : MemLp f 2 (volume.restrict K) :=
    normal_form_mass_chart_memLp X W.toConformalRealization i (compactNormalMass X W.toConformalRealization u) hK hKT
  have hLC (K : Set ℂ) (hK : IsCompact K) (hKT : K ⊆ e.target) :
      MemLp (fun w => (f w : ℂ)) 2 (volume.restrict K) := by
    have hf := hLo K hK hKT
    exact hf.of_le (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)
      (ae_of_all _ (fun _ => by simp))
  have hTest (φ : ℂ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφU : tsupport φ ⊆ e.target) : (∫ w, Δ φ w * f w) = ∫ w, φ w * V w * f w := by
    calc
      _ = ∫ w, f w * euclideanLaplacian φ w := by
        apply integral_congr_ae
        exact ae_of_all _ (fun w => by
          change Δ φ w * f w = f w * euclideanLaplacian φ w
          rw [euclideanLaplacian_eq_mathlib (hφ.contDiffAt.of_le (by simp))]
          exact mul_comm _ _)
      _ = ∫ w, f w * V w * φ w := normal_compact_form_eigen_chart X W.toConformalRealization u a hMode i φ hφ hφc hφU
      _ = _ := by apply integral_congr_ae; exact ae_of_all _ (fun _ => by ring)
  obtain ⟨r, hr, hR, g, hg, hAe, hEq⟩ := local_smooth_representative_of_locallyL2_weak_tests
    e.open_target hVC hLC (complex_weak_tests_of_real_weak_tests hLo e.open_target hV hTest) z hz
  let gR : ℂ → ℝ := Complex.reCLM ∘ g
  have hgR : ContDiff ℝ ∞ gR := Complex.reCLM.contDiff.comp hg
  refine ⟨r, hr, hR, gR, hgR, hAe.mono (fun w hw => by simp [gR, hw]), fun w hw => ?_⟩
  have hAt : ContDiffAt ℝ 2 g w := hg.contDiffAt.of_le (by simp)
  have hLap := hAt.laplacian_CLM_comp_left (l := Complex.reCLM)
  rw [euclideanLaplacian_eq_mathlib (hgR.contDiffAt.of_le (by simp))]
  change Δ (Complex.reCLM ∘ g) w = V w * gR w
  rw [hLap]
  change (Δ g w).re = V w * gR w
  rw [hEq hw]
  simp [gR, Complex.mul_re]

/-- At a surface point use a local cutoff to obtain a globally smooth real
function which is the given form mass near that point and satisfies its
original pointwise eigenvalue equation there. -/
theorem compact_form_mode_local_representative (u : compactNormalFormSpace X W.toConformalRealization) (a : ℝ)
    (hMode : ∀ q : compactNormalFormSpace X W.toConformalRealization,
      ⟪u, q⟫_ℝ = (a + 1) *
        ⟪compactNormalMass X W.toConformalRealization u,
          compactNormalMass X W.toConformalRealization q⟫_ℝ)
    (p : X) :
    letI := W.charts
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∃ g : X → ℝ,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ g ∧
      g =ᵐ[X.measure.restrict U] (compactNormalMass X W.toConformalRealization u : X → ℝ) ∧
      positiveLaplacianValue X W.toConformalRealization g p = a * g p := by
  let _ := W.charts
  let _ := W.analytic
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ X := isManifold_real_of_complex_analytic
  obtain ⟨i, hp⟩ := W.atlas.cover p
  let e := W.atlas.chart i
  let z := e p
  have hz : z ∈ e.target := e.map_source hp
  obtain ⟨r, hr, hR, g, hg, hAe, hEq⟩ := compact_form_mode_in_chart X W u a hMode i z hz
  obtain ⟨ηC, hηC, hηCc, hηCs, hηCOne⟩ := exists_nested_cutoff
    (isCompact_singleton (x := z)) isOpen_ball (singleton_subset_iff.mpr (mem_ball_self hr))
  let η : ℂ → ℝ := Complex.reCLM ∘ ηC
  have hη : ContDiff ℝ ∞ η := Complex.reCLM.contDiff.comp hηC
  have hηc : HasCompactSupport η := hηCc.comp_left Complex.zero_re
  have hηs : tsupport η ⊆ ball z r := (tsupport_comp_subset Complex.zero_re ηC).trans hηCs
  have hηOne : η =ᶠ[𝓝 z] (fun _ => 1) :=
    (hηCOne z (mem_singleton z)).mono (fun w hw => by simp [η, hw])
  obtain ⟨δ, hδ, hBoth⟩ := Metric.eventually_nhds_iff.mp
    (hηOne.and (isOpen_ball.mem_nhds (mem_ball_self hr)))
  let B := ball z δ
  have hBR : B ⊆ ball z r := fun w hw => (hBoth hw).2
  have hBT := hBR.trans hR
  let U := e.symm '' B
  have hU : IsOpen U := e.isOpen_image_symm_of_subset_target isOpen_ball hBT
  have hpU : p ∈ U := ⟨z, mem_ball_self hδ, e.left_inv hp⟩
  let f := extendRealFromChart e (η * g)
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f := contMDiff_extension_from_actual_chart
    (W.atlas.mem_atlas i) (hη.mul hg) hηc.mul_right (tsupport_mul_subset_left.trans (hηs.trans hR))
  have hfEq (w : ℂ) (hw : w ∈ B) : f (e.symm w) = g w := by
    simp [f, extendRealFromChart, e.map_target (hBT hw), e.right_inv (hBT hw), (hBoth hw).1]
  have hPred : ∀ᵐ w ∂volume.restrict e.target, e.symm w ∈ U → f (e.symm w) = compactNormalMass X W.toConformalRealization u (e.symm w) := by
    have heq := (ae_restrict_iff' isOpen_ball.measurableSet).mp hAe
    filter_upwards [ae_restrict_mem e.open_target.measurableSet, ae_restrict_of_ae heq] with w hw hew hwU
    obtain ⟨v, hvB, hvw⟩ := hwU
    have hvEq := e.symm.injOn (hBT hvB) hw hvw
    have hwB : w ∈ B := hvEq ▸ hvB
    exact (hfEq w hwB).trans (hew (hBR hwB))
  have hPredX := (normal_area_chart_volume_ae_iff X W.toConformalRealization i
    (fun x => x ∈ U → f x = compactNormalMass X W.toConformalRealization u x)).mpr hPred
  have hUS : U ⊆ e.source := fun x ⟨w, hw, hx⟩ => hx ▸ e.map_target (hBT hw)
  have hAeX : f =ᵐ[X.measure.restrict U] (compactNormalMass X W.toConformalRealization u : X → ℝ) := by
    filter_upwards [ae_restrict_mem hU.measurableSet,
      ae_restrict_of_ae_restrict_of_subset hUS hPredX] with x hx he
    exact he hx
  have hGerm : (fun w => f (e.symm w)) =ᶠ[𝓝 z] g := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ : z ∈ B)] with w hw
    exact hfEq w hw
  refine ⟨U, hU, hpU, f, hf, hAeX, ?_⟩
  have hfP : f p = g z := by
    rw [← e.left_inv hp]
    exact hfEq z (mem_ball_self hδ)
  rw [positiveLaplacianValue_in_chart X W.toConformalRealization (smooth_real_function_of_contMDiff X W.toConformalRealization hf) i hp,
    euclideanLaplacian_local_eq hGerm, hEq (mem_ball_self hr), hfP]
  have hW := (W.weight.positive i z hz).ne'
  change -(-a * W.weight.weight i z * g z) / W.weight.weight i z = a * g z
  field_simp [hW]

/-- Glue the unique local smooth eigenfunctions of the same original mass
class, retaining the actual pointwise Laplacian and measure. -/
theorem compact_form_mode_smooth_representative (u : compactNormalFormSpace X W.toConformalRealization) (a : ℝ)
    (hMode : ∀ q : compactNormalFormSpace X W.toConformalRealization,
      ⟪u, q⟫_ℝ = (a + 1) *
        ⟪compactNormalMass X W.toConformalRealization u,
          compactNormalMass X W.toConformalRealization q⟫_ℝ) :
    ∃ f : C(X, ℝ), IsSmoothRealFunction X W.toConformalRealization f ∧
      (∀ p, positiveLaplacianValue X W.toConformalRealization f p = a * f p) ∧
      (compactNormalMass X W.toConformalRealization u : X → ℝ) =ᵐ[X.measure] f := by
  let _ := W.charts
  let _ := W.analytic
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ X := isManifold_real_of_complex_analytic
  classical
  let _ := normal_area_isOpenPosMeasure X W.toConformalRealization
  choose U hU hP g hg hAe hEq using compact_form_mode_local_representative X W u a hMode
  let f (p : X) := g p p
  have hAgree (p : X) : EqOn f (g p) (U p) := by
    intro q hq
    let m := X.measure.restrict (U q ∩ U p)
    let v : X → ℝ := compactNormalMass X W.toConformalRealization u
    have hLeft : g q =ᵐ[m] v := ae_restrict_of_ae_restrict_of_subset inter_subset_left (hAe q)
    have hRight : g p =ᵐ[m] v := ae_restrict_of_ae_restrict_of_subset inter_subset_right (hAe p)
    have hSame : g q =ᵐ[X.measure.restrict (U q ∩ U p)] g p := hLeft.trans hRight.symm
    exact Measure.eqOn_open_of_ae_eq hSame ((hU q).inter (hU p))
      (hg q).continuous.continuousOn (hg p).continuous.continuousOn ⟨hP q, hq⟩
  have hGerm (p : X) : f =ᶠ[𝓝 p] g p := by
    filter_upwards [(hU p).mem_nhds (hP p)] with q hq
    exact hAgree p hq
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f := fun p => (hg p p).congr_of_eventuallyEq (hGerm p)
  have hSmooth := smooth_real_function_of_contMDiff X W.toConformalRealization hf
  refine ⟨⟨f, hSmooth.1⟩, hSmooth, ?_, ?_⟩
  · intro p
    let i := chartIndex W.atlas p
    let e := W.atlas.chart i
    have hp := chartIndex_mem W.atlas p
    have hz := e.map_source hp
    have hc : ContinuousAt e.symm (e p) :=
      (e.continuousOn_symm _ hz).continuousAt (e.open_target.mem_nhds hz)
    have hGermChart : (fun z => f (e.symm z)) =ᶠ[𝓝 (e p)] (fun z => g p (e.symm z)) := by
      apply (hGerm p).comp_tendsto
      simpa only [e.left_inv hp] using hc.tendsto
    change positiveLaplacianValue X W.toConformalRealization f p = a * f p
    rw [positiveLaplacianValue_in_chart X W.toConformalRealization hSmooth i hp, euclideanLaplacian_local_eq hGermChart,
      ← positiveLaplacianValue_in_chart X W.toConformalRealization (smooth_real_function_of_contMDiff X W.toConformalRealization (hg p)) i hp]
    exact hEq p
  · have hCover : univ ⊆ ⋃ p, U p := fun p _ => mem_iUnion.mpr ⟨p, hP p⟩
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hU hCover
    have hEach (p : X) : ∀ᵐ q ∂X.measure, q ∈ U p → compactNormalMass X W.toConformalRealization u q = f q :=
      (ae_restrict_iff' (hU p).measurableSet).mp
        ((hAe p).symm.trans ((ae_restrict_mem (hU p).measurableSet).mono (fun q hq => (hAgree p hq).symm)))
    have hAll : ∀ᵐ q ∂X.measure, ∀ p ∈ S, q ∈ U p → compactNormalMass X W.toConformalRealization u q = f q :=
      (ae_ball_iff S.finite_toSet.countable).mpr (fun p _ => hEach p)
    filter_upwards [hAll] with q hq
    obtain ⟨p, hp, hqu⟩ := mem_iUnion₂.mp (hS (mem_univ q))
    exact hq p hp hqu

end WP.V5.Spectral.NormalWeakH1
