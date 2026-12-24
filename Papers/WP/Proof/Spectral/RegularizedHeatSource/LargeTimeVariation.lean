import Papers.WP.Proof.Spectral.RegularizedHeatSource.ExpectedVariationTail
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PlaneDensity

/-! The high-energy and hyperbolic-plane terms in the large-time
determinant estimate (V.15). -/

noncomputable section
set_option autoImplicit false
universe u v w a

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Stage1.ActualEisensteinResidualSource WP.Task2.CoefficientsWindows
open WP.V5.Task2.CriticalMoving.Wrappers
open scoped _root_.Topology NNReal ENNReal MatrixGroups UpperHalfPlane

/-- The unchanged hyperbolic-plane term decays exponentially for real heat time. -/
theorem hyperbolic_plane_heat_density_exponential :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      ‖hyperbolicPlaneHeatDensity (t : ℂ)‖ ≤ C * Real.exp (-t / 4) := by
  let g (t r : ℝ) := ‖(r : ℂ) * Complex.exp (-(t : ℂ) * (r : ℂ)^2)‖
  have hG (t : ℝ) (ht : 0 < t) : Integrable (g t) :=
    (integrable_mul_cexp_neg_mul_sq (show 0 < (t : ℂ).re by simpa only [Complex.ofReal_re] using ht)).norm
  let C := 1 + (1/(4*Real.pi)) * ∫ r, g 1 r
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (integral_nonneg (fun _ => norm_nonneg _))))
  refine ⟨C,hC,fun t ht => ?_⟩
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hMono : (∫ r, g t r) ≤ ∫ r, g 1 r := by
    apply integral_mono (hG t ht') (hG 1 one_pos)
    intro r
    simp only [g,norm_mul,norm_cexp_neg_mul_sq,Complex.ofReal_re]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg r)]
  calc
    _ ≤ (1/(4*Real.pi)) * Real.exp (-t/4) * ∫ r, g t r :=
      hyperbolicPlaneHeatDensity_bound t ht' (t:ℂ) (by simp only [Complex.ofReal_re,le_refl])
    _ ≤ (1/(4*Real.pi)) * Real.exp (-t/4) * ∫ r, g 1 r :=
      mul_le_mul_of_nonneg_left hMono (by positivity)
    _ ≤ _ := by
      have hBase : (1/(4*Real.pi)) * (∫ r, g 1 r) ≤ C :=
        le_add_of_nonneg_left (by norm_num : 0 ≤ (1:ℝ))
      simpa only [mul_right_comm] using
        (mul_le_mul_of_nonneg_right hBase (Real.exp_pos (-t/4)).le)


variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)

/-- The expected actual high-energy variation at large times is dominated
by the same time-one expectation, uniformly over all energy thresholds. -/
theorem actual_wp_expected_high_energy_exponential
    (T : MulticurveTopology.{u,v,w,a} G H) (MI : MirzakhaniIntegration G H T)
    (AC : AmbientCurveCompatibility A T)
    (S : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource S M)
    (gs ns : ℕ → ℕ) (hn : Tendsto ns atTop atTop)
    (θ : ℝ) (hθ : 0 ≤ θ) (hRate : Tendsto (fun i => (gs i : ℝ) / (ns i : ℝ)) atTop (𝓝 θ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ (B : ℝ≥0) (t : ℝ), 1 ≤ t →
      Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        actualWpVariationHeatTail W hGraph E hE X t B) (wpProbability G (gs i) (ns i)) ∧
      (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        actualWpVariationHeatTail W hGraph E hE X t B ∂wpProbability G (gs i) (ns i)) ≤
        C * Real.exp (-(t-1)*(B:ℝ)) := by
  obtain ⟨C,hC,hBound⟩ := actual_wp_expected_intrinsic_variation_tail W hGraph E hE T MI AC S M N
    gs ns hn θ hθ hRate 1 one_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [hBound] with i hBound B t ht
  let a := Real.exp (-(t-1)*(B:ℝ))
  let Ω := G.Moduli (gs i) (ns i) (fun _ => 0)
  let P₀ := wpProbability G (gs i) (ns i)
  let F₁ (X : Ω) := actualWpVariationHeatTail W hGraph E hE X 1 0
  have hInt₁ : Integrable F₁ P₀ := (hBound 0).1
  have hExpect : (∫ X, F₁ X ∂P₀) ≤ C := by
    simpa only [NNReal.coe_zero,mul_zero,zero_div,Real.exp_zero,mul_one] using (hBound 0).2
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hPoint (X : Ω) :
      actualWpVariationHeatTail W hGraph E hE X t B ≤ a * F₁ X := by
    let μ := actualWpIntrinsicVariation W hGraph E hE X
    have hTime (x : ℝ≥0) (hx : x ∈ Ici B) :
        Real.exp (-t*(x:ℝ)) ≤ a * Real.exp (-(1:ℝ)*(x:ℝ)) := by
      rw [show a = Real.exp (-(t-1)*(B:ℝ)) from rfl,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have he := mul_le_mul_of_nonneg_left (show (B:ℝ) ≤ (x:ℝ) from hx) (sub_nonneg.mpr ht)
      linarith only [he]
    have hIt := (actual_wp_intrinsic_variation_heat_bound W hGraph E hE X t ht').1
    have hI₁ := (actual_wp_intrinsic_variation_heat_bound W hGraph E hE X 1 one_pos).1
    have hSet := integral_mono_ae hIt.integrableOn (hI₁.const_mul a).integrableOn
      ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all μ hTime))
    rw [integral_const_mul] at hSet
    have hWhole : (∫ x in Ici B, Real.exp (-(1:ℝ)*(x:ℝ)) ∂μ) ≤
        ∫ x in Ici (0 : ℝ≥0), Real.exp (-(1:ℝ)*(x:ℝ)) ∂μ := by
      apply setIntegral_mono_set hI₁.integrableOn
      · exact ae_of_all _ (fun _ => (Real.exp_pos _).le)
      · exact Eventually.of_forall (Ici_subset_Ici.mpr (zero_le : 0 ≤ B))
    change (∫ x in Ici B, Real.exp (-t*(x:ℝ)) ∂μ) / (ns i:ℝ) ≤
      a * ((∫ x in Ici (0:ℝ≥0), Real.exp (-(1:ℝ)*(x:ℝ)) ∂μ) / (ns i:ℝ))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hSet.trans (mul_le_mul_of_nonneg_left hWhole (Real.exp_pos _).le))
      (Nat.cast_nonneg _)
  have hIt : Integrable (fun X : Ω => actualWpVariationHeatTail W hGraph E hE X t B) P₀ := by
    apply (hInt₁.const_mul a).mono'
      (actual_wp_intrinsic_variation_tail_measurable W hGraph E hE T AC t ht' B).aestronglyMeasurable
    exact ae_of_all _ (fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (actual_wp_intrinsic_variation_tail_pointwise W hGraph E hE X t ht' B).1]
      exact hPoint X)
  refine ⟨hIt,?_⟩
  have hLe := integral_mono hIt (hInt₁.const_mul a) hPoint
  rw [integral_const_mul] at hLe
  exact hLe.trans (by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left hExpect (Real.exp_pos _).le)

end WP.V5.Stage1.RegularizedHeat
