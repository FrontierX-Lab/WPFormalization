import Papers.WP.Proof.Spectral.RegularizedHeatSource.LimitHeatAnalytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Cauchy's estimate on a larger compact time set transfers the proved
native expected supremum law to each fixed derivative in (19.13). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving.Wrappers
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal NNReal Pointwise

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)

/-- The full compact-time derivative law (19.13), for the original complex
heat against the canonical signed Radon representative. -/
theorem actual_wp_regularized_heat_derivative_compact_L1
    (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (K : Set ℂ) (hK : IsCompact K) (hKre : ∀ z ∈ K, 0 < z.re) (q : ℕ) :
    (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      sSup ((fun z => ‖iteratedDeriv q (fun w => actualWpRegularizedHeat W hGraph E hE X w/(ns i:ℂ)) z -
        iteratedDeriv q (wpRegularizedHeatLimit M θ) z‖) '' K)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      sSup ((fun z => ‖iteratedDeriv q (fun w => actualWpRegularizedHeat W hGraph E hE X w/(ns i:ℂ)) z -
        iteratedDeriv q (wpRegularizedHeatLimit M θ) z‖) '' K) ∂wpProbability G (gs i) (ns i))
      atTop (𝓝 0) := by
  rcases K.eq_empty_or_nonempty with he | hne
  · simp only [he,image_empty,Real.sSup_empty,integral_zero]
    exact ⟨Eventually.of_forall (fun _ => integrable_zero _ _ _),tendsto_const_nhds⟩
  obtain ⟨z₀,hz₀,hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
  let r : ℝ := z₀.re/2
  have hr : 0 < r := half_pos (hKre z₀ hz₀)
  have hm (z : ℂ) (hz : z ∈ K) : 2*r ≤ z.re := by
    have hh : z₀.re ≤ z.re := hmin hz
    dsimp [r]
    linarith
  let Kplus := K + Metric.closedBall (0:ℂ) r
  have hKplus : IsCompact Kplus := hK.add (isCompact_closedBall _ _)
  have hBall (z : ℂ) (hz : z ∈ K) : Metric.closedBall z r ⊆ Kplus := by
    intro w hw
    apply Set.mem_add.mpr
    refine ⟨z,hz,w-z,?_,by ring⟩
    simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hw
  have hKplusre (z : ℂ) (hz : z ∈ Kplus) : 0 < z.re := by
    obtain ⟨w,hw,v,hv,rfl⟩ := Set.mem_add.mp hz
    have hv' : w+v ∈ Metric.closedBall w r := by
      simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hv
    exact hr.trans_le (closedBall_rightHalfplane r (hm w hw) hv')
  obtain ⟨-,hI,hL⟩ := actual_wp_regularized_heat_compact_L1 W hGraph E hE T MI AC S M N
    gs ns hn θ hθ hRate Kplus hKplus hKplusre
  let Ω (i : ℕ) := G.Moduli (gs i) (ns i) (fun _ => 0)
  let p (i : ℕ) := wpProbability G (gs i) (ns i)
  let F (i : ℕ) (X : Ω i) (z : ℂ) := actualWpRegularizedHeat W hGraph E hE X z/(ns i:ℂ)
  let L := wpRegularizedHeatLimit M θ
  let δ (i : ℕ) (X : Ω i) (z : ℂ) := F i X z-L z
  let Q₀ (i : ℕ) (X : Ω i) := sSup ((fun z => dist (F i X z) (L z)) '' Kplus)
  let V (i : ℕ) (X : Ω i) (z : ℂ) := ‖iteratedDeriv q (F i X) z-iteratedDeriv q L z‖
  let Q (i : ℕ) (X : Ω i) := sSup ((V i X) '' K)
  let b := (q.factorial : ℝ)/r^q
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hLA : AnalyticOnNhd ℂ L {z : ℂ | 0 < z.re} :=
    wp_regularized_heat_limit_analyticOnNhd W hGraph E hE T MI AC S M N gs ns hn θ hθ hRate
  have hFA (i : ℕ) (X : Ω i) : AnalyticOnNhd ℂ (F i X) {z : ℂ | 0 < z.re} := by
    simp only [F,div_eq_mul_inv]
    exact (actual_wp_regularized_heat_analyticOnNhd W hGraph E hE X).mul analyticOnNhd_const
  have hM (i : ℕ) : Measurable (Q i) := by
    apply measurable_compact_sup K hK (V i)
    · intro z hz
      have hM0 (w : ℂ) (hw : 0 < w.re) : Measurable (fun X : Ω i => F i X w) :=
        (actual_wp_regularized_heat_measurable W hGraph E hE T AC w hw).div_const _
      exact ((heat_iteratedDeriv_measurable (F i) (hFA i) hM0 q z (hKre z hz)).sub_const _).norm
    · intro X
      simp only [V,iteratedDeriv_eq_iterate]
      exact ((((hFA i X).iterated_deriv q).continuousOn.mono hKre).sub
        ((hLA.iterated_deriv q).continuousOn.mono hKre)).norm
  have hB (i : ℕ) (X : Ω i) : Q i X ≤ b * Q₀ i X := by
    apply csSup_le (hne.image _)
    rintro _ ⟨z,hz,rfl⟩
    have hDA : AnalyticOnNhd ℂ (δ i X) {z : ℂ | 0 < z.re} := (hFA i X).sub hLA
    have hDiff : DifferentiableOn ℂ (δ i X) (closure (Metric.ball z r)) := by
      apply hDA.differentiableOn.mono
      intro w hw
      exact hKplusre w (hBall z hz ((closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall) hw))
    have hCont : ContinuousOn (fun w => dist (F i X w) (L w)) Kplus := by
      simp only [dist_eq_norm]
      exact (hDA.continuousOn.mono hKplusre).norm
    have hBB : BddAbove ((fun w => dist (F i X w) (L w)) '' Kplus) :=
      (hKplus.image_of_continuousOn hCont).bddAbove
    have hS (w : ℂ) (hw : w ∈ Metric.sphere z r) : ‖δ i X w‖ ≤ Q₀ i X := by
      rw [show ‖δ i X w‖ = dist (F i X w) (L w) from (dist_eq_norm _ _).symm]
      exact le_csSup hBB (mem_image_of_mem _ (hBall z hz (Metric.sphere_subset_closedBall hw)))
    have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le q hr hDiff.diffContOnCl hS
    have hsub : iteratedDeriv q (δ i X) z = iteratedDeriv q (F i X) z-iteratedDeriv q L z :=
      iteratedDeriv_sub (hFA i X z (hKre z hz)).contDiffAt (hLA z (hKre z hz)).contDiffAt
    rw [hsub] at hh
    change ‖iteratedDeriv q (F i X) z-iteratedDeriv q L z‖ ≤ b*Q₀ i X
    unfold b
    convert hh using 1
    ring
  have hN (i : ℕ) (X : Ω i) : 0 ≤ Q i X := Real.sSup_nonneg (by
    rintro _ ⟨z,_,rfl⟩
    exact norm_nonneg _)
  have hIq : ∀ᶠ i in atTop, Integrable (Q i) (p i) := by
    filter_upwards [hI] with i hi
    apply (hi.const_mul b).mono' (hM i).aestronglyMeasurable
    exact ae_of_all _ (fun X => by
      change ‖Q i X‖ ≤ b*Q₀ i X
      rw [Real.norm_eq_abs,abs_of_nonneg (hN i X)]
      exact hB i X)
  refine ⟨hIq,?_⟩
  have hLt := hL.const_mul b
  rw [mul_zero] at hLt
  apply squeeze_zero' (Eventually.of_forall (fun i => integral_nonneg (hN i))) ?_ hLt
  filter_upwards [hI,hIq] with i hi hqi
  have hh := integral_mono hqi (hi.const_mul b) (hB i)
  rwa [integral_const_mul] at hh

end WP.V5.Stage1.RegularizedHeat
