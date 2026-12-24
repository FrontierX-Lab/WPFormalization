import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergSeriesSummability
import Papers.WP.Proof.Spectral.RegularizedHeatSource.DeterminantTimeWindow
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The actual fixed-surface small-time orbital bound with the literal
primitive period lower bound of that same complete surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w
namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory WP WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Task2.CriticalMoving.Wrappers
open scoped _root_.Topology MatrixGroups UpperHalfPlane

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} (W : ClassicalWPSource B)

/-- For the original full positive orbital heat of each fixed WP
surface, the actual period lower bound gives Gaussian small-time decay. -/
theorem actual_wp_orbital_heat_fixed_small_exponential {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) :
    ∃ a C : ℝ, 0<a ∧ 0<C ∧ ∀ t : ℝ, 0<t → t≤1/2 →
      0≤(actualWpFullHeatOrbital W X (t:ℂ)).re ∧
      (actualWpFullHeatOrbital W X (t:ℂ)).re ≤ C*Real.exp (-a/t) := by
  let L := sourceLift W g n hs X
  have hf := source_lift_finite_area (A.model g n X).surface (hc g n X) L
  obtain ⟨d,hd,hdLow⟩ := actual_unoriented_primitive_period_lower L.group hf
  obtain ⟨C,hC,hSmall⟩ := actual_wp_orbital_heat_small_exponential_of_period_lower W hs X d hd hdLow
  exact ⟨d^2/16,C,by positivity,hC,fun t ht h => ⟨
    (actual_wp_full_heat_orbital_real_nonnegative W X t ht).2,hSmall t ht h⟩⟩

/-- The original fixed-source integral at the small positive-time
endpoint converges on every stable physical surface. -/
theorem actual_wp_orbital_heat_fixed_small_integrable {g n : ℕ} (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) :
    IntegrableOn (fun t : ℝ => (actualWpFullHeatOrbital W X (t:ℂ)).re/t) (Ioo 0 1) := by
  obtain ⟨a,C,ha,hC,hB⟩ := actual_wp_orbital_heat_fixed_small_exponential W hs X
  let f (t : ℝ) := (actualWpFullHeatOrbital W X (t:ℂ)).re/t
  have hCont : ContinuousOn f (Ioi 0) :=
    (Complex.continuous_re.comp_continuousOn (actual_wp_orbital_heat_time_continuousOn W X)).div
      continuousOn_id (fun t ht => ne_of_gt (show 0<t from ht))
  have hLo : IntegrableOn f (Ioc (0:ℝ) (1/2)) := by
    let μ := (volume : Measure ℝ).restrict (Ioc 0 (1/2))
    let : IsFiniteMeasure μ := by
      constructor
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono Ioc_subset_Icc_self) isCompact_Icc.measure_lt_top
    have hM : AEStronglyMeasurable f μ :=
      (hCont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    refine (integrable_const (C/a)).mono' hM ?_
    filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioc] with t ht
    have ht' : 0<t := ht.1
    obtain ⟨h₀,hB'⟩ := hB t ht' ht.2
    have hn : 0≤f t := div_nonneg h₀ ht'.le
    have hExp : Real.exp (-a/t) ≤ t/a := by
      rw [neg_div,Real.exp_neg]
      exact (inv_anti₀ (div_pos ha ht') (by linarith [Real.add_one_le_exp (a/t)])).trans_eq (inv_div _ _)
    rw [Real.norm_of_nonneg hn]
    calc
      _ ≤ (C*Real.exp (-a/t))/t := div_le_div_of_nonneg_right hB' ht'.le
      _ ≤ (C*(t/a))/t := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hC.le) ht'.le
      _ = _ := by field_simp
  have hHi : IntegrableOn f (Ioc (1/2:ℝ) 1) :=
    ((hCont.mono (show Icc (1/2:ℝ) 1⊆Ioi 0 from fun t ht =>
      (by norm_num : (0:ℝ)<1/2).trans_le ht.1)).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hAll : IntegrableOn f (Ioc (0:ℝ) 1) := by
    rw [←Ioc_union_Ioc_eq_Ioc (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1)]
    exact hLo.union hHi
  rw [IntegrableOn,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact hAll

end WP.V5.Stage1.RegularizedHeat
