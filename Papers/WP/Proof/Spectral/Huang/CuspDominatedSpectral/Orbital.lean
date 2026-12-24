import Papers.WP.Proof.Spectral.Huang.ActualDenseFullL1.Source
import Papers.WP.Proof.Spectral.Huang.PositiveDensityLimit.ActualTests
import Papers.WP.Proof.Spectral.Huang.Mean.SmoothPolynomialCertificate.Complete

/-! Actual upstream data for n-normalized spectral transfer. These are
consequences of the proved full orbital L1, not new normal geometry fields. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology
universe u v w z
namespace WP.V5.Spectral.CuspDominated
open WP WP.External WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.V5.Local.Joint
open CriticalCountProof CriticalMeanProof SharpFirstMoment PositiveDensityLimit
open MeasureTheory Set Filter Real WP.V5.Stage1.OrbitalEndpoint

lemma eventual_cusp_domain (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop) :
    ∀ᶠ i in atTop, 3 ≤ gs i ∧ 1 ≤ ns i ∧ gs i ≤ ns i := by
  filter_upwards [hg.eventually_ge_atTop 3,
    (WP.V5.DenseSimple.cusps_tendsto gs ns hg hd).eventually_ge_atTop 1,
    hd.eventually_ge_atTop 1] with i hgi hni hdi
  refine ⟨hgi,hni,?_⟩
  have hgp : 0 < (gs i : ℝ) := by exact_mod_cast (show 0 < gs i by omega)
  have hh : (gs i : ℝ) ≤ (ns i : ℝ) := by
    simpa only [one_mul] using (le_div_iff₀ hgp).mp hdi
  exact_mod_cast hh

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : HuangCarrierGeometry G H)
  (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (D : ClassicalBorderedWPSource W A.bordered)
  (Top : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H Top)
  (AC : AmbientCurveCompatibility A.ambient Top)
include B W D Top MI AC

/-- Actual same-M supplier, including eventual integrability. -/
theorem actual_cusp_orbital_L1 (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (f : ℝ → ℝ) (T B0 : ℝ) (hf : HuangTest f T B0) (hsm : ContDiff ℝ (⊤ : ℕ∞) f) :
    (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      huangPrimitiveOrbital H X f T / (ns i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |huangPrimitiveOrbital H X f T / (ns i : ℝ) - criticalOrbitalFunctional A.bordered f T|
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) :=
  WP.V5.DenseFullL1.original_full_orbital_dense_l1 H Top MI A.ambient AC B W D.slices
    A.bordered D.native gs ns hg hd f T B0 hf hsm

/-- The real fixed-base O(n) bound needed by Root's trace/count budget,
proved from the actual full orbital L1. No global legacy integrability
projection is used. The finitely many exceptional indices are free. -/
theorem base_absolute_moment_on_cusp_scale (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (b : HuangBump) (d : HuangPolynomialData G H A b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in atTop,
      (∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
        |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length|
          ∂wpProbability G (gs i) (ns i)) ≤ M*(ns i : ℝ) := by
  let m := criticalOrbitalFunctional A.bordered (huangConvolutionTest b 1) d.length
  have ht : HuangTest (huangConvolutionTest b 1) d.length d.bound := by
    simpa only [Nat.cast_one,one_mul] using d.convolution_tests 1 le_rfl
  have hh := actual_cusp_orbital_L1 A B W D Top MI AC gs ns hg hd _ _ _ ht
    (ShiftedFourier.actual_convolution_test_smooth_compact b 1 le_rfl).2
  refine ⟨|m|+1,by positivity,?_⟩
  have he := (tendsto_order.mp hh.2).2 1 zero_lt_one
  filter_upwards [eventual_cusp_domain gs ns hg hd,hh.1,he] with i hi hn hei
  let : IsProbabilityMeasure (wpProbability G (gs i) (ns i)) :=
    positive_cusps_probability G (gs i) (ns i) (by unfold WP.Stable;omega) hi.2.1
  have hnp : 0 < (ns i : ℝ) := by exact_mod_cast (show 0 < ns i by omega)
  have hm : Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length / (ns i : ℝ) - m|)
        (wpProbability G (gs i) (ns i)) := (hn.sub (integrable_const m)).abs
  have hb : (∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length / (ns i : ℝ)|
        ∂wpProbability G (gs i) (ns i)) ≤ |m|+1 := by
    have hle := integral_mono hn.abs (hm.add (integrable_const |m|))
      (fun X => by
        simpa only [Pi.add_apply,sub_zero] using abs_sub_le
          (huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length / (ns i : ℝ)) m 0)
    have hEq := integral_add hm (integrable_const |m|)
    simp only [integral_const,probReal_univ,one_smul] at hEq
    simp only [Pi.add_apply] at hle
    rw [hEq] at hle
    dsimp only [m] at *
    linarith
  simp only [abs_div,abs_of_pos hnp,integral_div] at hb
  exact (div_le_iff₀ hnp).mp hb

end WP.V5.Spectral.CuspDominated
