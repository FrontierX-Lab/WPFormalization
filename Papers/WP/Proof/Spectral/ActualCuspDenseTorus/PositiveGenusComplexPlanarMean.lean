import Papers.WP.Proof.Spectral.ActualCuspDenseTorus.PositiveGenusPlanarMean
import Papers.WP.Proof.Spectral.ActualCuspDenseComplex.ComplexHeatBoxMean

/-! Signed and complex genus-one (and fixed positive-genus) planar means,
with the original finite primitive catalogue and unbounded Jacobian tests. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseTorus
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.Stage1.RegularizedHeat.CuspDenseWaist
open WP.V5.Stage1.RegularizedHeat.CuspDenseComplex

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)
include T MI

theorem fixed_positive_genus_signed_planar_mean (g : ℕ) (hg : 1 ≤ g)
    (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℝ) (hf : Measurable f)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) R)) :
    (∀ᶠ j : ℕ in atTop, Integrable (fun X : G.Moduli g j (fun _ => 0) =>
      planarSum H X R f) (wpProbability G g j)) ∧
    Tendsto (fun j : ℕ => (∫ X : G.Moduli g j (fun _ => 0), planarSum H X R f
      ∂wpProbability G g j) / (j : ℝ)) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) R, f t * t * criticalPlanarDensity P G t)) := by
  let fp (t : ℝ) := max (f t) 0
  let fn (t : ℝ) := max (-f t) 0
  have hfp : Measurable fp := hf.max measurable_const
  have hfn : Measurable fn := hf.neg.max measurable_const
  have hfp0 : ∀ t, 0 ≤ fp t := fun _ => le_max_right _ _
  have hfn0 : ∀ t, 0 ≤ fn t := fun _ => le_max_right _ _
  have hpJ : IntegrableOn (fun t => fp t * t) (Icc (0 : ℝ) R) :=
    positive_part_jacobian_integrable R f hf hJac
  have hnJ : IntegrableOn (fun t => fn t * t) (Icc (0 : ℝ) R) := by
    apply positive_part_jacobian_integrable R (fun t => -f t) hf.neg
    apply hJac.neg.congr
    exact Eventually.of_forall (fun t => by dsimp only [Pi.neg_apply]; ring)
  have hp := fixed_positive_genus_planar_real_mean H T MI g hg R hR fp hfp hfp0 hpJ
  have hq := fixed_positive_genus_planar_real_mean H T MI g hg R hR fn hfn hfn0 hnJ
  have hpI : ∀ᶠ n : ℕ in atTop, Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      planarSum H X R fp) (wpProbability G g n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact positive_genus_planar_jacobian_integrable H T MI hg hn R fp hfp hfp0 hpJ
  have hnI : ∀ᶠ n : ℕ in atTop, Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      planarSum H X R fn) (wpProbability G g n) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact positive_genus_planar_jacobian_integrable H T MI hg hn R fn hfn hfn0 hnJ
  have he {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) :
      planarSum H X R f = planarSum H X R fp - planarSum H X R fn := by
    unfold planarSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro γ _
    exact (positive_negative_identity (f (H.length γ))).symm
  have hI : ∀ᶠ j : ℕ in atTop, Integrable (fun X : G.Moduli g j (fun _ => 0) =>
      planarSum H X R f) (wpProbability G g j) := by
    filter_upwards [hpI, hnI] with j hpj hnj
    apply (hpj.sub hnj).congr
    exact Eventually.of_forall (fun X => (he X).symm)
  refine ⟨hI, ?_⟩
  have hpc := critical_jacobian_test_integrable P G R fp hpJ
  have hnc := critical_jacobian_test_integrable P G R fn hnJ
  have htarget : (∫ t in Icc (0 : ℝ) R, f t * t * criticalPlanarDensity P G t) =
      (∫ t in Icc (0 : ℝ) R, fp t * t * criticalPlanarDensity P G t) -
        (∫ t in Icc (0 : ℝ) R, fn t * t * criticalPlanarDensity P G t) := by
    rw [← integral_sub hpc hnc]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => by
      dsimp only
      rw [← sub_mul, ← sub_mul, show fp t - fn t = f t from positive_negative_identity _])
  rw [htarget]
  apply (hp.sub hq).congr'
  filter_upwards [hpI, hnI] with j hpj hnj
  simp_rw [he]
  rw [integral_sub hpj hnj]
  ring

omit T MI in
lemma original_planarSum_re {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (R : ℝ) (f : ℝ → ℂ) :
    (planarSum H X R f).re = planarSum H X R (fun t => (f t).re) := by
  unfold planarSum
  exact map_sum Complex.reCLM _ _

omit T MI in
lemma original_planarSum_im {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (R : ℝ) (f : ℝ → ℂ) :
    (planarSum H X R f).im = planarSum H X R (fun t => (f t).im) := by
  unfold planarSum
  exact map_sum Complex.imCLM _ _

include T MI in
theorem fixed_positive_genus_complex_planar_mean (g : ℕ) (hg : 1 ≤ g)
    (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℂ) (hf : Measurable f)
    (hJac : IntegrableOn (fun t => f t * (t : ℂ)) (Icc (0 : ℝ) R)) :
    (∀ᶠ j : ℕ in atTop, Integrable (fun X : G.Moduli g j (fun _ => 0) =>
      planarSum H X R f) (wpProbability G g j)) ∧
    Tendsto (fun j : ℕ => (∫ X : G.Moduli g j (fun _ => 0), planarSum H X R f
      ∂wpProbability G g j) / (j : ℂ)) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) R, f t * (t : ℂ) * (criticalPlanarDensity P G t : ℂ))) := by
  have hr := fixed_positive_genus_signed_planar_mean H T MI g hg R hR
    (fun t => (f t).re) (Complex.measurable_re.comp hf) (complex_jacobian_re_integrable R f hJac)
  have hi := fixed_positive_genus_signed_planar_mean H T MI g hg R hR
    (fun t => (f t).im) (Complex.measurable_im.comp hf) (complex_jacobian_im_integrable R f hJac)
  have hI : ∀ᶠ j : ℕ in atTop, Integrable (fun X : G.Moduli g j (fun _ => 0) =>
      planarSum H X R f) (wpProbability G g j) := by
    filter_upwards [hr.1, hi.1] with j hrj hij
    apply Integrable.re_im_iff.mp
    constructor
    · simpa only [RCLike.re_eq_complex_re, original_planarSum_re] using hrj
    · simpa only [RCLike.im_eq_complex_im, original_planarSum_im] using hij
  refine ⟨hI, ?_⟩
  have htarget := critical_complex_jacobian_integrable P G R f hJac
  have htr := integral_re htarget
  have hti := integral_im htarget
  simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at htr
  simp only [RCLike.im_eq_complex_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add] at hti
  have ht := hr.2.ofReal.add (hi.2.ofReal.mul_const Complex.I)
  have heq : ((∫ t in Icc (0 : ℝ) R, (f t).re * t * criticalPlanarDensity P G t : ℝ) : ℂ) +
      ((∫ t in Icc (0 : ℝ) R, (f t).im * t * criticalPlanarDensity P G t : ℝ) : ℂ) * Complex.I =
      ∫ t in Icc (0 : ℝ) R, f t * (t : ℂ) * (criticalPlanarDensity P G t : ℂ) := by
    rw [htr, hti]
    exact Complex.re_add_im _
  rw [heq] at ht
  apply ht.congr'
  filter_upwards [hI] with j hj
  have hjr := integral_re hj
  have hji := integral_im hj
  simp only [RCLike.re_eq_complex_re, original_planarSum_re] at hjr
  simp only [RCLike.im_eq_complex_im, original_planarSum_im] at hji
  rw [hjr, hji]
  have hc : (j : ℂ) = ((j : ℝ) : ℂ) := by norm_cast
  rw [hc]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im, mul_zero,
      mul_one, add_zero, zero_add, sub_zero]

open WP.V5.Stage1.RegularizedHeat.SimpleHeat

/-- The actual planar catalogue, literal complex heat kernel and ALL positive
repetitions at genus one (and every fixed positive genus), with no heat-L1 input. -/
theorem fixed_positive_genus_full_complex_planar_heat_box_mean (g : ℕ) (hg : 1 ≤ g)
    (R : ℝ) (hR : 0 ≤ R) (z : ℂ) (hz : 0 < z.re) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      planarSum H X R (complexWaistWeight (fun _ => 0) z)) (wpProbability G g n)) ∧
    Tendsto (fun n : ℕ => (∫ X : G.Moduli g n (fun _ => 0),
      planarSum H X R (complexWaistWeight (fun _ => 0) z) ∂wpProbability G g n) /
        (n : ℂ)) atTop (𝓝 (∫ L in Icc (0 : ℝ) R,
          complexWaistWeight (fun _ => 0) z L * (L : ℂ) * (criticalPlanarDensity P G L : ℂ))) :=
  fixed_positive_genus_complex_planar_mean H T MI g hg R hR
    (complexWaistWeight (fun _ => 0) z)
    (measurable_complexWaistWeight (fun _ => 0) measurable_const z)
    (full_complex_heat_waist_jacobian_integrable R z hz)

theorem positive_genus_absolute_heat_planar_integrable {g n : ℕ}
    (hg : 1 ≤ g) (hn : 2 ≤ n) (R : ℝ) (z : ℂ) (hz : 0 < z.re) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      planarSum H X R (absoluteFullHeatWaist z)) (wpProbability G g n) :=
  positive_genus_planar_jacobian_integrable H T MI hg hn R
    (absoluteFullHeatWaist z) (absolute_full_heat_waist_measurable z)
    (absolute_full_heat_waist_nonneg z) (absolute_full_heat_waist_jacobian_integrable z hz R)

end WP.V5.Stage1.RegularizedHeat.CuspDenseTorus
