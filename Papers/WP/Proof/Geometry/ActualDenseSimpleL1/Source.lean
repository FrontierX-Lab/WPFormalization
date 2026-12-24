import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Signed
import Papers.WP.Proof.Geometry.SimpleSmallWaist.FullL1
import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Definitions

/-! The original full simple orbital statistic in the cusp-dominated
regime g→∞ and n/g→∞. Every positive repetition is retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology
universe u v w z
namespace WP.V5.DenseSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.SmallWaist
open WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.CoefficientsVolume.SimpleWaist WP.V5.Stage1.OrbitalEndpoint

/-- Literal normalization of the existing canonical critical functional. -/
lemma critical_simple_eq_integral (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (W : ℝ → ℝ) :
    criticalSimpleFunctional P G W =
      ∫t in Ioi (0 : ℝ), simpleWaistWeight W t*t*criticalPlanarDensity P G t := by
  unfold criticalSimpleFunctional criticalSimpleIntegrand criticalPlanarDensity
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun t => by dsimp only;ring)

lemma critical_simple_eq_box (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P)
    (W : ℝ → ℝ) (R : ℝ) (hzero : ∀ t : ℝ, R < t → W t = 0) :
    criticalSimpleFunctional P G W =
      ∫t in Icc (0 : ℝ) R, simpleWaistWeight W t*t*criticalPlanarDensity P G t := by
  rw [critical_simple_eq_integral]
  have hz : ∀ t ∈ Ioi (0 : ℝ) \ Ioc 0 R,
      simpleWaistWeight W t*t*criticalPlanarDensity P G t = 0 := by
    intro t ht
    have hR : R < t := by
      have hnot := ht.2
      simp only [mem_Ioc,not_and] at hnot
      exact lt_of_not_ge (hnot ht.1)
    rw [waist_weight_zero_of_support_bound W R hzero t ht.1 hR,zero_mul,zero_mul]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self hz]
  exact integral_Icc_eq_integral_Ioc.symm

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H T)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain)

include B MI in
/-- Actual SAME-source SIMPLE orbital L1, beyond the first mean. The
source normalization is n, and the regime retains g→∞ explicitly. -/
theorem original_full_simple_orbital_dense_l1 (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (W : ℝ → ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) W)
    (hsupport : HasCompactSupport W) (heven : ∀ t : ℝ, W (-t) = W t) :
    (∀ᶠi in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      fullStatistic H W X / (ns i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |fullStatistic H W X / (ns i : ℝ) - criticalSimpleFunctional P G W|
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  obtain ⟨R,_M,hR,_hM,_hb,hzero⟩ := compact_test_bounds W hsmooth.continuous hsupport
  have hJac : IntegrableOn (fun t => |simpleWaistWeight W t| * t) (Icc (0 : ℝ) R) := by
    simpa only [mul_comm] using waist_jacobian_integrable_box W hsmooth hsupport heven R
  have hh := original_signed_simple_dense_l1 H T MI A AC B gs ns hg hd R (by linarith)
    (simpleWaistWeight W) (waist_weight_measurable W hsmooth.continuous.measurable) hJac
  simpa only [fullStatistic_eq_simpleSum H W R hzero,critical_simple_eq_box P G W R hzero]
    using hh

end WP.V5.DenseSimple
