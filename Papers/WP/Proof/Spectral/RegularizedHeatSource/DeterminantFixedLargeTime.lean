import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantTimeWindow
import Papers.WP.Proof.Spectral.RegularizedHeatSource.LargeTimeVariation
import Papers.WP.Proof.Spectral.CriticalMatching.ActualTruncatedCount
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! For a fixed actual surface the zero-subtracted large-time orbital
heat has an exponential moment. The rate may depend on that surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Stage1.ActualEisensteinResidualSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.Task2.CoefficientsWindows
open scoped _root_.Topology NNReal ENNReal MatrixGroups UpperHalfPlane

private theorem actual_positive_subquarter_gap
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    ∃ d : ℝ≥0, 0 < (d:ℝ) ∧ (d:ℝ) ≤ 1/8 ∧
      ActualOperator.lowEnergyMeasure Γ hG {e | e.val ≤ (d:ℝ)} = 0 := by
  let S := CriticalMatching.actualWindowEnergies Γ hG 1
  have hS : S.Finite := CriticalMatching.actualWindowEnergies_finite Γ hG 1
  have hD : ∃ r : ℝ, 0 < r ∧ r ≤ 1/8 ∧ ∀ e ∈ S, r < (e.val:ℝ) := by
    by_cases h : S.Nonempty
    · obtain ⟨e,he,hMin⟩ := Set.exists_min_image S (fun x : ActualOperator.LowEnergy => x.val) hS h
      have he₀ : 0 < e.val := he.1
      refine ⟨min (1/8) (e.val/2),lt_min (by norm_num) (half_pos he₀),min_le_left _ _,?_⟩
      exact fun f hf => (lt_of_le_of_lt (min_le_right _ _) (half_lt_self he₀)).trans_le (hMin f hf)
    · exact ⟨1/8,by norm_num,le_rfl,fun e he => (h ⟨e,he⟩).elim⟩
  obtain ⟨r,hr,hq,hNo⟩ := hD
  let d : ℝ≥0 := ⟨r,hr.le⟩
  refine ⟨d,hr,hq,?_⟩
  have hEmpty (e : ActualOperator.LowEnergy) : e ∉ CriticalMatching.actualWindowEnergies Γ hG (d:ℝ) := by
    intro he
    have he' : e ∈ S := ⟨he.1,he.2.1.trans (hq.trans (by norm_num)),he.2.2⟩
    exact (hNo e he').not_ge he.2.1
  rw [CriticalMatching.actualLowMeasure_window_finset_sum Γ hG (d:ℝ) ∅
    (fun e => iff_of_false (Finset.notMem_empty e) (hEmpty e)),Finset.sum_empty]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hGraph : SourceGraphCertificates W)
  (E : SourceEisensteinFamily W hGraph) (hE : SourceEisensteinIdentification W hGraph E)

include E hE in
/-- The same finite-area source has a true one-surface exponential
large-time rate after subtraction of the constant eigenfunction. -/
theorem actual_wp_orbital_heat_fixed_large_exponential {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      ‖actualWpFullHeatOrbital W X (t:ℂ)-1‖ ≤ C*Real.exp (-δ*t) := by
  obtain ⟨d,hd,hq,hGap⟩ := actual_positive_subquarter_gap (sourceLift W g n hs X).group (hGraph g n hs X)
  let μ := actualWpIntrinsicVariation W hGraph E hE X
  let F (t : ℝ) (x : ℝ≥0) := Real.exp (-t*(x:ℝ))
  let V := ∫ x, F 1 x ∂μ
  let A₀ := 2*Real.pi*(2*(g:ℝ)-2+(n:ℝ))
  have hA : 0 ≤ A₀ := by
    have hgn : (2:ℝ) < 2*(g:ℝ)+(n:ℝ) := by exact_mod_cast hs
    exact mul_nonneg (by positivity) (by linarith)
  have hV : 0 ≤ V := integral_nonneg (fun _ => (Real.exp_pos _).le)
  obtain ⟨Cp,hCp,hPlane⟩ := hyperbolic_plane_heat_density_exponential
  let C := Real.exp (d:ℝ)*V+A₀*Cp+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨d,C,hd,hC,fun t ht => ?_⟩
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hPoint := actual_wp_orbital_heat_sub_one_bound W hGraph E hE hs X t ht' d hq
  have hRest :
      (ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group (hGraph g n hs X)).restrict
        {e | e.val ≤ (d:ℝ)} = 0 :=
    Measure.restrict_eq_zero.mpr hGap
  rw [hRest,integral_zero_measure,zero_add] at hPoint
  have hI (s : ℝ) (hs : 0 < s) : Integrable (F s) μ :=
    (actual_wp_intrinsic_variation_heat_bound W hGraph E hE X s hs).1
  let a := Real.exp (-(t-1)*(d:ℝ))
  have hSub (x : ℝ≥0) (hx : x ∈ Ici d) : F t x ≤ a*F 1 x := by
    rw [show a*F 1 x = Real.exp (-(t-1)*(d:ℝ)+(-(1:ℝ)*(x:ℝ))) from (Real.exp_add _ _).symm]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (show (d:ℝ) ≤ (x:ℝ) from hx) (sub_nonneg.mpr ht)
    linarith only [hh]
  have hTail : (∫ x in Ici d, F t x ∂μ) ≤ a*V := by
    have hh := integral_mono_ae (hI t ht').integrableOn ((hI 1 one_pos).const_mul a).integrableOn
      ((ae_restrict_iff' measurableSet_Ici).mpr (ae_of_all μ hSub))
    rw [integral_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (hI 1 one_pos) (ae_of_all _ (fun _ => (Real.exp_pos _).le))) (Real.exp_pos _).le)
  have hExp : a = Real.exp (d:ℝ)*Real.exp (-(d:ℝ)*t) := by
    rw [←Real.exp_add]
    congr 1
    dsimp [a]
    ring
  have hExpPlane : Real.exp (-t/4) ≤ Real.exp (-(d:ℝ)*t) := by
    apply Real.exp_le_exp.mpr
    have hd4 : (d:ℝ) ≤ 1/4 := hq.trans (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right hd4 ht'.le]
  calc
    _ ≤ (∫ x in Ici d, F t x ∂μ) + A₀*‖hyperbolicPlaneHeatDensity (t:ℂ)‖ := hPoint
    _ ≤ a*V+A₀*(Cp*Real.exp (-t/4)) :=
      add_le_add hTail (mul_le_mul_of_nonneg_left (hPlane t ht) hA)
    _ ≤ _ := by
      rw [hExp]
      dsimp only [C]
      have h := mul_le_mul_of_nonneg_left hExpPlane
        (mul_nonneg hA hCp.le)
      calc
        _ ≤ (Real.exp (d:ℝ)*V + A₀*Cp)*Real.exp (-(d:ℝ)*t) := by
          nlinarith only [h]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le

include E hE in
/-- The exact real zero-subtracted source tail has an exponential time
moment on the same normalized surface. -/
theorem actual_wp_orbital_heat_fixed_large_moment {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) :
    ∃ δ : ℝ, 0 < δ ∧
      IntegrableOn (fun t : ℝ => Real.exp (δ*t) *
        |((actualWpFullHeatOrbital W X (t:ℂ)).re-1)/t|) (Ioi 1) := by
  obtain ⟨r,C,hr,hC,hB⟩ := actual_wp_orbital_heat_fixed_large_exponential W hGraph E hE hs X
  refine ⟨r/2,half_pos hr,?_⟩
  let f (t : ℝ) := Real.exp ((r/2)*t)*|((actualWpFullHeatOrbital W X (t:ℂ)).re-1)/t|
  have hc : ContinuousOn f (Ioi 1) := by
    have hO := (actual_wp_orbital_heat_time_continuousOn W X).mono
      (Ioi_subset_Ioi (show (0:ℝ) ≤ 1 by norm_num))
    have hR := Complex.continuous_re.comp_continuousOn hO
    exact ((show Continuous (fun t : ℝ => Real.exp ((r/2)*t)) by fun_prop).continuousOn).mul
      (((hR.sub continuousOn_const).div continuousOn_id (fun _ ht => (zero_lt_one.trans ht).ne')).abs)
  have hI := (integrableOn_exp_mul_Ioi (show -(r/2)<0 by linarith) 1).const_mul C
  apply hI.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioi] with t ht
  have ht' : 1 < t := ht
  have ht₀ : 0 < t := zero_lt_one.trans ht'
  rw [show ‖f t‖ = f t from Real.norm_of_nonneg (by dsimp [f]; positivity)]
  have hAbs : |((actualWpFullHeatOrbital W X (t:ℂ)).re-1)/t| ≤ C*Real.exp (-r*t) := by
    rw [abs_div,abs_of_pos ht₀,←Complex.one_re,←Complex.sub_re]
    refine (div_le_self (abs_nonneg _) ht'.le).trans ((Complex.abs_re_le_norm _).trans (hB t ht'.le))
  calc
    _ ≤ Real.exp ((r/2)*t)*(C*Real.exp (-r*t)) :=
      mul_le_mul_of_nonneg_left hAbs (Real.exp_pos _).le
    _ = C*(Real.exp ((r/2)*t)*Real.exp (-r*t)) := by ring
    _ = _ := by
      rw [←Real.exp_add]
      congr 2
      ring

end WP.V5.Stage1.RegularizedHeat
