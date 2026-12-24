import Papers.WP.Proof.Spectral.Huang.PositiveDensityLimit.ApproximationLimit
import Papers.WP.Proof.Spectral.Huang.PositiveDensityTransfer.FiniteQ
import Papers.WP.Proof.Spectral.Funnel.ShiftedFourier.ActualTests
import Papers.WP.Proof.Spectral.PositiveOrbitalFunctional.Definitions
import Papers.WP.Proof.Coefficients.V5LeadingFixedDensity.Parameters

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.PositiveDensityLimit
open WP.External CriticalCountProof CriticalMeanProof SharpFirstMoment
open MeasureTheory Set Filter Polynomial Real
open scoped _root_.Topology

lemma actual_polynomial_test_smooth (b : HuangBump) (p : Polynomial ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (huangPolynomialTest b p) := by
  unfold huangPolynomialTest
  apply ContDiff.sum
  intro j _hj
  by_cases hz : j=0
  · subst j
    simpa only [huangConvolutionTest, ite_true, mul_zero] using
      (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (0 : ℝ)))
  · exact contDiff_const.mul (ShiftedFourier.actual_convolution_test_smooth_compact b j (by omega)).2

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)

/-- The actual upstream Eq.19.4 L1 target, for smooth compact even physical
Huang tests and the SAME A.bordered literal orbital functional. This Prop
has NO inhabitant here: it is an explicit internal reduction premise, not
an added geometry field, spectral limit, positivity or law assumption. -/
def actualOrbitalL1Target (gs ns : ℕ → ℕ) (lam : ℝ) : Prop :=
  ∀ (f : ℝ → ℝ) (T B0 : ℝ), 0<T → ContDiff ℝ (⊤ : ℕ∞) f → HuangTest f T B0 →
    Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |huangPrimitiveOrbital H X f T/(gs i : ℝ)-
        WP.V5.Stage1.PositiveFunctional.orbitalFunctional A.bordered lam f T|
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0)

lemma eventual_positive_density_domain (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop (𝓝 lam)) :
    ∀ᶠ i in atTop, 3≤gs i ∧ 1≤ns i ∧ (ns i : ℝ)≤(lam+1)*(gs i : ℝ) := by
  have hn := WP.V5.Stage1.LeadingLimit.cusps_tendsto_of_positive_density gs ns hg lam hlam hdensity
  filter_upwards [hg.eventually_ge_atTop 3,hn.eventually_ge_atTop 1,
    (tendsto_order.mp hdensity).2 (lam+1) (by linarith)] with i hgi hni hdi
  refine ⟨hgi,hni,?_⟩
  exact (div_le_iff₀ (by exact_mod_cast (show 0<gs i by omega))).mp hdi.le

lemma eventual_actual_wp_probability (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop (𝓝 lam)) :
    ∀ᶠ i in atTop, IsProbabilityMeasure (wpProbability G (gs i) (ns i)) := by
  filter_upwards [eventual_positive_density_domain gs ns hg lam hlam hdensity] with i hi
  exact positive_cusps_probability G (gs i) (ns i) (by unfold WP.Stable;omega) hi.2.1

/-- The required fixed-h O(g) budget is PRODUCED from its actual upstream
L1 convergence. Only eventual normal parameters are used. -/
lemma base_absolute_moment_of_actual_orbital_L1 (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop (𝓝 lam))
    (hOrb : actualOrbitalL1Target G H A gs ns lam)
    (b : HuangBump) (d : HuangPolynomialData G H A b) :
    ∃ M : ℝ, 0≤M ∧ ∀ᶠ i in atTop,
      (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length|
          ∂wpProbability G (gs i) (ns i))≤M*(gs i : ℝ) := by
  let m := WP.V5.Stage1.PositiveFunctional.orbitalFunctional A.bordered lam
    (huangConvolutionTest b 1) d.length
  have ht : HuangTest (huangConvolutionTest b 1) d.length d.bound := by
    simpa only [Nat.cast_one, one_mul] using d.convolution_tests 1 le_rfl
  have hh := hOrb _ d.length d.bound (by linarith [d.length_ge_one])
    (ShiftedFourier.actual_convolution_test_smooth_compact b 1 le_rfl).2 ht
  refine ⟨|m|+1,by positivity,?_⟩
  have he := (tendsto_order.mp hh).2 1 zero_lt_one
  filter_upwards [eventual_positive_density_domain gs ns hg lam hlam hdensity,he] with i hi hei
  let : IsProbabilityMeasure (wpProbability G (gs i) (ns i)) :=
    positive_cusps_probability G (gs i) (ns i) (by unfold WP.Stable;omega) hi.2.1
  have hgp : 0<(gs i : ℝ) := by exact_mod_cast (show 0<gs i by omega)
  have ho := A.orbital_integrable (gs i) (ns i) hi.1 _ _ _ ht
  have hn : Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length/(gs i : ℝ))
      (wpProbability G (gs i) (ns i)) := ho.div_const _
  have hm : Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length/(gs i : ℝ)-m|)
      (wpProbability G (gs i) (ns i)) := (hn.sub (integrable_const m)).abs
  have hb : (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length/(gs i : ℝ)|
      ∂wpProbability G (gs i) (ns i))≤1+|m| := by
    calc
      _ ≤ ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
          |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length/(gs i : ℝ)-m|+|m|
          ∂wpProbability G (gs i) (ns i) := by
        apply integral_mono hn.abs (hm.add (integrable_const _))
        intro X
        simpa only [Pi.add_apply, Pi.abs_apply, Pi.div_apply, sub_zero] using
          abs_sub_le (huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length/(gs i : ℝ)) m 0
      _ = (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
          |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length/(gs i : ℝ)-m|
          ∂wpProbability G (gs i) (ns i))+|m| := by
        rw [integral_add hm (integrable_const _)]
        simp only [integral_const,probReal_univ,one_smul]
      _ ≤ _ := by dsimp only [m] at *; linarith
  simp only [abs_div,abs_of_pos hgp,integral_div] at hb
  exact (div_le_iff₀ hgp).mp (by linarith :
    (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length|
      ∂wpProbability G (gs i) (ns i))/(gs i : ℝ)≤|m|+1)

end WP.V5.Spectral.PositiveDensityLimit
