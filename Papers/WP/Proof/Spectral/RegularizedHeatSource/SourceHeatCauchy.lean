import Papers.WP.Proof.Spectral.RegularizedHeatSource.SourceSpectralAnalytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue

/-! The same WP integrable envelope also bounds every Cauchy derivative
on a narrower positive half-plane. -/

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

lemma closedBall_rightHalfplane (t : ℝ) {z : ℂ} (hz : 2*t ≤ z.re) :
    Metric.closedBall z t ⊆ {w : ℂ | t ≤ w.re} := by
  intro w hw
  have hd : ‖w-z‖ ≤ t := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hw
  have hh := (neg_le_abs (w-z).re).trans (Complex.abs_re_le_norm (w-z))
  rw [Complex.sub_re] at hh
  change t ≤ w.re
  linarith

lemma heat_halfplane_cauchy_bound {f : ℂ → ℂ} {t C : ℝ} (ht : 0 < t)
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re}) (hb : ∀ z : ℂ, t ≤ z.re → ‖f z‖ ≤ C)
    (q : ℕ) (z : ℂ) (hz : 2*t ≤ z.re) :
    ‖iteratedDeriv q f z‖ ≤ (q.factorial : ℝ)*C/t^q := by
  have hB := closedBall_rightHalfplane t hz
  have hd : DifferentiableOn ℂ f (closure (Metric.ball z t)) := by
    apply hf.differentiableOn.mono
    intro y hy
    have hclos := (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall) hy
    exact ht.trans_le (hB hclos)
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le q ht hd.diffContOnCl
    (fun y hy => hb y (hB (Metric.sphere_subset_closedBall hy)))

private theorem rightHalfplane_convex (t : ℝ) : Convex ℝ {w : ℂ | t ≤ w.re} := by
  intro x hx y hy a b ha hb hab
  change t ≤ x.re at hx
  change t ≤ y.re at hy
  change t ≤ (a • x+b • y).re
  simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  calc
    t = a*t+b*t := by rw [←add_mul,hab,one_mul]
    _ ≤ a*x.re+b*y.re := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

lemma heat_halfplane_lipschitz_bound {f : ℂ → ℂ} {t C : ℝ} (ht : 0 < t)
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re}) (hb : ∀ z : ℂ, t ≤ z.re → ‖f z‖ ≤ C)
    {z w : ℂ} (hz : 2*t ≤ z.re) (hw : 2*t ≤ w.re) : ‖f z-f w‖ ≤ (C/t)*dist z w := by
  have hC : 0 ≤ C := (norm_nonneg (f (t:ℂ))).trans (hb (t:ℂ) (by simp))
  let c : ℝ≥0 := ⟨C/t,div_nonneg hC ht.le⟩
  have hl : LipschitzOnWith c f {w : ℂ | 2*t ≤ w.re} := by
    apply (rightHalfplane_convex (2*t)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    · intro y hy
      have hy' : 0 < y.re := (show 0 < 2*t by positivity).trans_le hy
      exact (hf y hy').differentiableAt.hasDerivAt.hasDerivWithinAt
    · intro y hy
      rw [←NNReal.coe_le_coe,coe_nnnorm]
      change ‖deriv f y‖ ≤ C/t
      simpa only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,one_mul,pow_one]
        using heat_halfplane_cauchy_bound ht hf hb 1 y hy
  rw [←dist_eq_norm]
  exact hl.dist_le_mul _ hz _ hw

/-- Every fixed complex derivative of the canonical normalized WP heat
admits an integrable envelope whose mean is bounded independently of type. -/
theorem actual_wp_regularized_heat_derivative_expected_envelope
    (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ))
    (t : ℝ) (ht : 0 < t) (q : ℕ) :
    ∃ B : ℝ, 0 < B ∧ (∀ᶠ i in atTop,
      ∃ f : G.Moduli (gs i) (ns i) (fun _ => 0) → ℝ,
        Integrable f (wpProbability G (gs i) (ns i)) ∧
        (∫ X, f X ∂wpProbability G (gs i) (ns i)) ≤ B ∧
        ∀ X z, 2*t ≤ z.re → ‖iteratedDeriv q
          (fun z => actualWpRegularizedHeat W hGraph E hE X z / (ns i : ℂ)) z‖ ≤ f X) := by
  obtain ⟨C,hC,hL⟩ := actual_wp_regularized_heat_expected_envelope W hGraph E hE T MI AC S M N
    gs ns hn θ hθ hRate t ht
  let b : ℝ := (q.factorial : ℝ)/t^q
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b*C,mul_pos hb hC,?_⟩
  filter_upwards [hL] with i hi
  obtain ⟨f,hf,hfB,hfH⟩ := hi
  refine ⟨fun X => b*f X,hf.const_mul b,?_,?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hfB hb.le
  · intro X z hz
    have hA : AnalyticOnNhd ℂ (fun z => actualWpRegularizedHeat W hGraph E hE X z / (ns i:ℂ))
        {z : ℂ | 0 < z.re} := by
      simp only [div_eq_mul_inv]
      exact (actual_wp_regularized_heat_analyticOnNhd W hGraph E hE X).mul analyticOnNhd_const
    convert heat_halfplane_cauchy_bound ht hA (hfH X) q z hz using 2
    dsimp [b]
    ring

end WP.V5.Stage1.RegularizedHeat
