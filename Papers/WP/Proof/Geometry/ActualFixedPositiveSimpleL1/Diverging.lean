import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.Source
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Signed

/-! The previously proved diverging-genus physical-weight L1 already allows
Borel signed weights. Use the true Huang Jacobian bound to retain f(0). -/
noncomputable section
set_option autoImplicit false
open scoped Topology
universe u v w z
namespace WP.V5.PositiveFixedSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.SmallWaist WP.V5.DenseSimple WP.V5.FixedSimple
open WP.V5.Stage1.PositivePlanar.Weighted WP.V5.Stage1.OrbitalEndpoint
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain)

include B MI in
theorem original_diverging_full_simple_borel_l1 (gs ns : ℕ→ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (hr : Tendsto (fun i=>(gs i:ℝ)/(ns i:ℝ)) atTop (𝓝 0))
    (f : ℝ→ℝ) (T0 C : ℝ) (hf : WP.V5.Spectral.HuangTest f T0 C) :
    (∀ᶠi in atTop,Integrable (fun X : G.Moduli (gs i) (ns i) (fun _=>0) =>
      fullStatistic H f X/(ns i:ℝ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i=>∫X : G.Moduli (gs i) (ns i) (fun _=>0),
      |fullStatistic H f X/(ns i:ℝ)-criticalSimpleFunctional P G f|
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  have hd : Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop atTop := by
    have hp : ∀ᶠi in atTop,0<(gs i:ℝ)/(ns i:ℝ) := by
      filter_upwards [hg.eventually_ge_atTop 1,hn.eventually_ge_atTop 1] with i hgi hni
      exact div_pos (by exact_mod_cast (show 0<gs i by omega))
        (by exact_mod_cast (show 0<ns i by omega))
    have ht : Tendsto (fun i=>(gs i:ℝ)/(ns i:ℝ)) atTop (𝓝[>] (0:ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hr,hp⟩
    simpa only [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp ht
  have hzero : ∀t : ℝ,T0<t→f t=0 :=
    fun t ht=>hf.2.2.2.2.2 t (ht.trans_le (le_abs_self t))
  have hJ : IntegrableOn (fun t=>|simpleWaistWeight f t| * t) (Icc (0:ℝ) T0) := by
    apply (huang_waist_jacobian_integrable f T0 C hf T0).norm.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1]
  have h := original_signed_simple_dense_l1 H T MI A AC B gs ns hg hd T0 hf.1
    (simpleWaistWeight f) (waist_weight_measurable f hf.2.2.1) hJ
  simpa only [fullStatistic_eq_simpleSum H f T0 hzero,critical_simple_eq_box P G f T0 hzero] using h

end WP.V5.PositiveFixedSimple
