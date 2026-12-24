import Papers.WP.Proof.Spectral.RegularizedHeatSource.ExpectedVariationTail
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ActualPositiveHeat
import Papers.WP.Proof.Spectral.RegularizedHeatSource.UniformLargeTimeVariation

/-! The actual expected heat estimate for the large-time endpoint (V.15). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w a
namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.SharpFirstMoment WP.V5.AmbientSpectral WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology NNReal ENNReal MatrixGroups UpperHalfPlane

private theorem exp_shifted_time_le_inv_sqrt (b : ℝ) (hb : 0 < b) (t : ℝ) (ht : 2 ≤ t) :
    Real.exp (-(t-1)*b) ≤ (2/b)/Real.sqrt t := by
  have ht' : 0 < t := by linarith
  have hSq := Real.sq_sqrt ht'.le
  have hSqrt : Real.sqrt t ≤ t := by
    have h : 1 ≤ Real.sqrt t := by
      have h' := Real.sqrt_le_sqrt (show (1:ℝ) ≤ t by linarith)
      simpa using h'
    have hm := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg t)
    nlinarith
  have hTime : Real.sqrt t / 2 ≤ t - 1 := by linarith
  have hbT : 0 < Real.sqrt t*b/2 := by positivity
  have hMain : Real.sqrt t*b/2 ≤ Real.exp ((t-1)*b) := by
    have hM := mul_le_mul_of_nonneg_right hTime hb.le
    linarith [Real.add_one_le_exp ((t-1)*b)]
  rw [neg_mul, Real.exp_neg]
  calc
    _ ≤ (Real.sqrt t*b/2)⁻¹ := inv_anti₀ hbT hMain
    _ = _ := by field_simp

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (Top : MulticurveTopology.{u,v,w,a} G H) (A : AmbientRealization H)
  (AC : AmbientCurveCompatibility A Top) (B : SourceBundle A AC.complete_domain)
  (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)
  (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)
  (MI : MirzakhaniIntegration G H Top) (Slices : ClassicalBorderedSlices W)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)

include hGraph E hE S RH MI Slices M N in
/-- The first inequality in (V.15), uniform over all (g\le\alpha n)
on the original WP law. The genuine constant mode is subtracted. -/
theorem actual_wp_orbital_heat_sub_one_mean
    (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 3 ≤ n₀ ∧
    ∀ g n : ℕ, n₀ ≤ n → (g : ℝ) ≤ α*(n : ℝ) →
      ∀ t : ℝ, 2 ≤ t →
        Integrable (fun X : G.Moduli g n (fun _ => 0) =>
          ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/(n:ℝ)) (wpProbability G g n) ∧
        (∫ X : G.Moduli g n (fun _ => 0),
          ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/(n:ℝ) ∂wpProbability G g n) ≤ C/Real.sqrt t := by
  obtain ⟨v,hv,hLow⟩ := actual_wp_positive_low_heat_bound Top A AC B W hGraph S RH MI Slices M N
  let d : ℝ≥0 := ⟨v,hv.1.le⟩
  have hd : 0 < (d:ℝ) := hv.1
  obtain ⟨Cl,hCl,nl,hLe⟩ := hLow α hα
  obtain ⟨Ch,hCh,nh,hn3,hHi⟩ :=
    actual_wp_uniform_expected_high_energy_exponential W hGraph E hE Top MI AC Slices M N α
  obtain ⟨Cp,hCp,hPlane⟩ := hyperbolic_plane_heat_density_exponential
  let Ap := 2*Real.pi*(2*α+1)
  let C := Cl + Ch*(2/(d:ℝ)) + Ap*Cp*8
  have hAp : 0 < Ap := by dsimp [Ap]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,max nl nh,hn3.trans (le_max_right _ _),?_⟩
  intro g n hn hgn t ht
  have hn₃ : 3 ≤ n := (hn3.trans (le_max_right _ _)).trans hn
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  have ht₁ : 1 ≤ t := by linarith
  have ht' : 0 < t := by linarith
  let Ω := G.Moduli g n (fun _=>0)
  let μ := wpProbability G g n
  let : IsProbabilityMeasure μ := positive_cusps_probability G g n hs (by omega)
  let a (X : Ω) := ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/(n:ℝ)
  let low (X : Ω) :=
    (∫ e in {e | e.val ≤ v}, Real.exp (-t*e.val)
      ∂ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X))
  let lowN (X : Ω) :=
    ∫⁻ e in {e | e.val ≤ v}, ENNReal.ofReal (Real.exp (-t*e.val))
      ∂ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)
  let hi (X : Ω) := actualWpVariationHeatTail W hGraph E hE X t d
  let p := Ap*‖hyperbolicPlaneHeatDensity (t:ℂ)‖
  obtain ⟨hLowM,hLowB⟩ := hLe g n hs hgn ((le_max_left _ _).trans hn) t ht'
  have hLowMb : Measurable lowN := hLowM
  have hLowBb : (∫⁻ X, lowN X ∂μ) ≤ ENNReal.ofReal (Cl*(n:ℝ)/Real.sqrt t) := hLowB
  have hLowFin : (∫⁻ X, lowN X ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLowBb
  have hLowEq (X : Ω) : low X = (lowN X).toReal := by
    exact integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun _ => (Real.exp_pos _).le))
      ((measurable_const.mul measurable_subtype_coe).exp).aestronglyMeasurable
  have hLowI : Integrable low μ :=
    (integrable_toReal_of_lintegral_ne_top hLowMb.aemeasurable hLowFin).congr (ae_of_all _ (fun X => (hLowEq X).symm))
  have hLowE : (∫ X, low X ∂μ) ≤ Cl*(n:ℝ)/Real.sqrt t := by
    simp_rw [hLowEq]
    rw [integral_toReal hLowMb.aemeasurable (ae_lt_top' hLowMb.aemeasurable hLowFin)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hLowBb).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hA := hHi g n ((le_max_right _ _).trans hn) hgn d t ht₁
  have hHiI : Integrable hi μ := hA.1
  have hHiE : (∫ X, hi X ∂μ) ≤ (Ch*(2/(d:ℝ)))/Real.sqrt t :=
    hA.2.trans (by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (exp_shifted_time_le_inv_sqrt d hd t ht) hCh.le)
  have hPP : p ≤ Ap*Cp*8/Real.sqrt t := by
    have hExp : Real.exp (-t/4) ≤ 8/Real.sqrt t := by
      calc
        _ ≤ Real.exp (-(t-1)*(1/4)) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ (2/(1/4))/Real.sqrt t := exp_shifted_time_le_inv_sqrt _ (by norm_num) t ht
        _ = _ := by norm_num
    calc
      _ ≤ Ap*(Cp*Real.exp (-t/4)) := mul_le_mul_of_nonneg_left (hPlane t ht₁) hAp.le
      _ ≤ Ap*(Cp*(8/Real.sqrt t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp hCp.le) hAp.le
      _ = _ := by ring
  have hPt (X : Ω) : a X ≤ low X/(n:ℝ)+hi X+p := by
    have hRatio :
        (2*Real.pi*(2*(g:ℝ)-2+(n:ℝ))) / (n:ℝ) ≤ Ap := by
      apply (div_le_iff₀ hnR).mpr
      dsimp [Ap]
      linarith only [mul_le_mul_of_nonneg_left hgn (show 0 ≤ 4*Real.pi by positivity),
        Real.pi_pos]
    change ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖/(n:ℝ) ≤ _
    calc
      _ ≤ low X/(n:ℝ)+hi X+
          ((2*Real.pi*(2*(g:ℝ)-2+(n:ℝ)))/(n:ℝ))*‖hyperbolicPlaneHeatDensity (t:ℂ)‖ := by
        have hPoint := actual_wp_orbital_heat_sub_one_bound W hGraph E hE hs X t ht' d hv.2
        change ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖ ≤ low X +
          (∫ x in Ici d, Real.exp (-t*(x:ℝ)) ∂actualWpIntrinsicVariation W hGraph E hE X) +
          (2*Real.pi*(2*(g:ℝ)-2+(n:ℝ)))*‖hyperbolicPlaneHeatDensity (t:ℂ)‖ at hPoint
        simpa only [hi,actualWpVariationHeatTail,add_div,mul_div_right_comm] using
          div_le_div_of_nonneg_right hPoint hnR.le
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hRatio (norm_nonneg _)) _
  have hM : Measurable a := by
    have hr : 0 < (t:ℂ).re := by simpa only [Complex.ofReal_re] using ht'
    exact ((actual_wp_full_heat_orbital_measurable W Top AC (t:ℂ) hr).sub measurable_const).norm.div_const _
  have hD₁ : Integrable (fun X => low X/(n:ℝ)) μ := hLowI.div_const _
  have hD₀ : Integrable (fun X => low X/(n:ℝ)+hi X+p) μ := (hD₁.add hHiI).add (integrable_const p)
  have hAI : Integrable a μ := hD₀.mono' hM.aestronglyMeasurable (ae_of_all _ (fun X => by
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (norm_nonneg _) hnR.le)]
    exact hPt X))
  refine ⟨hAI,?_⟩
  calc
    _ ≤ ∫ X, low X/(n:ℝ)+hi X+p ∂μ := integral_mono hAI hD₀ hPt
    _ = (∫ X, low X ∂μ)/(n:ℝ) + (∫ X, hi X ∂μ) + p := by
      have hsplit₁ : (∫ X : Ω, low X/(n:ℝ)+hi X+p ∂μ) =
          (∫ X : Ω, low X/(n:ℝ)+hi X ∂μ) + (∫ _ : Ω, p ∂μ) := by
        simpa only [Pi.add_apply] using (integral_add (hD₁.add hHiI) (integrable_const p))
      rw [hsplit₁,integral_add hD₁ hHiI,integral_div,integral_const]
      simp
      rfl
    _ ≤ Cl/Real.sqrt t + (Ch*(2/(d:ℝ)))/Real.sqrt t + Ap*Cp*8/Real.sqrt t := by
      have hL := div_le_div_of_nonneg_right hLowE hnR.le
      have he : (Cl*(n:ℝ)/Real.sqrt t)/(n:ℝ) = Cl/Real.sqrt t := by field_simp
      rw [he] at hL
      exact add_le_add (add_le_add hL hHiE) hPP
    _ = _ := by dsimp [C]; ring

end WP.V5.Stage1.RegularizedHeat
