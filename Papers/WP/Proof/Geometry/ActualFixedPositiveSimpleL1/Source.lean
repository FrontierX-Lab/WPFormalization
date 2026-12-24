import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.Signed

/-! Original fixed-positive-genus SIMPLE orbital L1 with ALL positive repetitions and
arbitrary signed Borel Huang tests, including nonzero value at zero. -/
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
theorem original_positive_fixed_full_simple_orbital_l1 (g : ℕ) (hg : 1≤g) (f : ℝ → ℝ) (T0 C : ℝ)
    (hf : WP.V5.Spectral.HuangTest f T0 C) :
    (∀ᶠ n in atTop, Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      fullStatistic H f X/(n : ℝ)) (wpProbability G g n)) ∧
    Tendsto (fun n => ∫ X : G.Moduli g n (fun _ => 0),
      |fullStatistic H f X/(n : ℝ)-criticalSimpleFunctional P G f|
        ∂wpProbability G g n) atTop (𝓝 0) := by
  have hzero : ∀ t : ℝ, T0 < t → f t=0 :=
    fun t ht => hf.2.2.2.2.2 t (ht.trans_le (le_abs_self t))
  have hJ : IntegrableOn (fun t => |simpleWaistWeight f t| * t) (Icc (0 : ℝ) T0) := by
    apply (huang_waist_jacobian_integrable f T0 C hf T0).norm.congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1]
  have h := original_positive_fixed_signed_simple_l1 H T MI A AC B g hg T0 hf.1
    (simpleWaistWeight f) (waist_weight_measurable f hf.2.2.1) hJ
  simpa only [fullStatistic_eq_simpleSum H f T0 hzero,critical_simple_eq_box P G f T0 hzero] using h

end WP.V5.PositiveFixedSimple
