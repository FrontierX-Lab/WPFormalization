import Papers.WP.Proof.Spectral.RegularizedHeatSource.CompactTimeL1
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SourceHeatCauchy

/-! The compact complex-time L¹ convergence of the canonical signed WP
heat. The deterministic function uses the original cutoff limit only. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.Geometry.HyperbolicModel WP.Task2.CoefficientsWindows
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal NNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)

/-- The deterministic heat functional formed from the original limit of
smooth length cutoffs and the original hyperbolic-plane area factor. -/
def wpRegularizedHeatLimit (M : HuangBorderedModuliFamily.{u,v,w} G) (θ : ℝ) (z : ℂ) : ℂ := by
  classical
  exact (((2*Real.pi*(1+2*θ):ℝ):ℂ)*hyperbolicPlaneHeatDensity z) +
    if h : ∃ L : ℂ, Tendsto (fun R : ℝ => wpHeatCutoffValue M θ R z) atTop (𝓝 L)
      then h.choose else 0

theorem actual_wp_regularized_heat_limit_L1
    (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (z : ℂ) (hz : 0 < z.re) :
    (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      actualWpRegularizedHeat W hGraph E hE X z / (ns i : ℂ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      dist (actualWpRegularizedHeat W hGraph E hE X z / (ns i : ℂ)) (wpRegularizedHeatLimit M θ z)
      ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨L,hcut,hI,hL⟩ := actual_wp_regularized_spectral_heat_L1 W hGraph E hE T MI AC S M N
    gs ns hn θ hθ hRate z hz
  refine ⟨hI,?_⟩
  have he : ∃ L : ℂ, Tendsto (fun R : ℝ => wpHeatCutoffValue M θ R z) atTop (𝓝 L) := ⟨L,hcut⟩
  rw [wpRegularizedHeatLimit,dite_eq_left he,tendsto_nhds_unique he.choose_spec hcut]
  simpa only [dist_eq_norm] using hL

/-- The original expected supremum over compact sets of complex times,
which is (19.13) at derivative order zero. -/
theorem actual_wp_regularized_heat_compact_L1
    (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (K : Set ℂ) (hK : IsCompact K) (hKre : ∀ z ∈ K, 0 < z.re) :
    ContinuousOn (wpRegularizedHeatLimit M θ) K ∧
      (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        sSup ((fun z => dist (actualWpRegularizedHeat W hGraph E hE X z / (ns i : ℂ))
          (wpRegularizedHeatLimit M θ z)) '' K)) (wpProbability G (gs i) (ns i))) ∧
      Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        sSup ((fun z => dist (actualWpRegularizedHeat W hGraph E hE X z / (ns i : ℂ))
          (wpRegularizedHeatLimit M θ z)) '' K) ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  have htime : ∃ t : ℝ, 0 < t ∧ ∀ z ∈ K, 2*t ≤ z.re := by
    rcases K.eq_empty_or_nonempty with he | hn
    · refine ⟨1,one_pos,fun z hz => ?_⟩
      simp [he] at hz
    · obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hn Complex.continuous_re.continuousOn
      refine ⟨z.re/2,half_pos (hKre z hz),?_⟩
      intro w hw
      have hh : z.re ≤ w.re := hmin hw
      linarith
  obtain ⟨t,ht,htr⟩ := htime
  obtain ⟨C,hC,hEnv⟩ := actual_wp_regularized_heat_expected_envelope W hGraph E hE T MI AC S M N
    gs ns hn θ hθ hRate t ht
  let Ω (i : ℕ) := G.Moduli (gs i) (ns i) (fun _ => 0)
  let p (i : ℕ) := wpProbability G (gs i) (ns i)
  let F (i : ℕ) (X : Ω i) (z : ℂ) := actualWpRegularizedHeat W hGraph E hE X z / (ns i : ℂ)
  have hP : ∀ᶠ i in atTop, IsProbabilityMeasure (p i) := by
    filter_upwards [hn.eventually_ge_atTop 3] with i hi
    exact positive_cusps_probability G _ _ (by unfold WP.Stable; omega) (by omega)
  have hpoint (z : ℂ) (hz : z ∈ K) := actual_wp_regularized_heat_limit_L1 W hGraph E hE T MI AC S M N
    gs ns hn θ hθ hRate z (hKre z hz)
  refine compact_time_expected_sup_tendsto p hP K hK F (wpRegularizedHeatLimit M θ) ?_
    (fun z hz => (hpoint z hz).1) (fun z hz => (hpoint z hz).2) (C/t) (by positivity) ?_
  · intro i z hz
    exact (actual_wp_regularized_heat_measurable W hGraph E hE T AC z (hKre z hz)).div_const _
  · filter_upwards [hEnv] with i hi
    obtain ⟨f,hf,hfB,hfH⟩ := hi
    refine ⟨fun X => f X/t,hf.div_const t,?_,?_,?_⟩
    · intro X
      have hp := (norm_nonneg (F i X (t:ℂ))).trans (hfH X (t:ℂ) (by simp))
      exact div_nonneg hp ht.le
    · rw [integral_div]
      exact div_le_div_of_nonneg_right hfB ht.le
    · intro X z hz w hw
      have hA : AnalyticOnNhd ℂ (F i X) {z : ℂ | 0 < z.re} := by
        simp only [F,div_eq_mul_inv]
        exact (actual_wp_regularized_heat_analyticOnNhd W hGraph E hE X).mul analyticOnNhd_const
      rw [dist_eq_norm (F i X z) (F i X w)]
      exact heat_halfplane_lipschitz_bound ht hA (hfH X) (htr z hz) (htr w hw)

end WP.V5.Stage1.RegularizedHeat
