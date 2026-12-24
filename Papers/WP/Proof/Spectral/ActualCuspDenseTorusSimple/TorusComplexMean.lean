import Papers.WP.Proof.Spectral.ActualCuspDenseTorusSimple.TorusSimpleMean
import Papers.WP.Proof.Spectral.ActualCuspDenseComplex.ComplexHeatBoxMean

/-! Signed and complex actual full-simple torus means, with all original
curve types, all allocations and every positive heat repetition retained. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseTorusSimple
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar.Weighted WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.SmallWaist
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.Stage1.RegularizedHeat.CuspDenseWaist
open WP.V5.Stage1.RegularizedHeat.CuspDenseComplex
open WP.V5.Stage1.RegularizedHeat.SimpleHeat

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)
include T MI

theorem torus_signed_simple_mean (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℝ) (hf : Measurable f)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) R)) :
    (∀ᶠ j : ℕ in atTop, Integrable (fun X : G.Moduli 1 j (fun _ => 0) =>
      simpleSum H X R f) (wpProbability G 1 j)) ∧
    Tendsto (fun j : ℕ => (∫ X : G.Moduli 1 j (fun _ => 0), simpleSum H X R f
      ∂wpProbability G 1 j) / (j : ℝ)) atTop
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
  have hp := torus_nonnegative_simple_real_mean H T MI R hR fp hfp hfp0 hpJ
  have hq := torus_nonnegative_simple_real_mean H T MI R hR fn hfn hfn0 hnJ
  have hpI := torus_nonnegative_simple_eventually_integrable H T MI
    R hR fp hfp hfp0 hpJ
  have hnI := torus_nonnegative_simple_eventually_integrable H T MI
    R hR fn hfn hfn0 hnJ
  have he {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) :
      simpleSum H X R f = simpleSum H X R fp - simpleSum H X R fn := by
    unfold simpleSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro γ _
    exact (positive_negative_identity (f (H.length γ))).symm
  have hI : ∀ᶠ j : ℕ in atTop, Integrable (fun X : G.Moduli 1 j (fun _ => 0) =>
      simpleSum H X R f) (wpProbability G 1 j) := by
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

include T MI in
theorem torus_complex_simple_mean (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℂ) (hf : Measurable f)
    (hJac : IntegrableOn (fun t => f t * (t : ℂ)) (Icc (0 : ℝ) R)) :
    (∀ᶠ j : ℕ in atTop, Integrable (fun X : G.Moduli 1 j (fun _ => 0) =>
      simpleSum H X R f) (wpProbability G 1 j)) ∧
    Tendsto (fun j : ℕ => (∫ X : G.Moduli 1 j (fun _ => 0), simpleSum H X R f
      ∂wpProbability G 1 j) / (j : ℂ)) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) R, f t * (t : ℂ) * (criticalPlanarDensity P G t : ℂ))) := by
  have hr := torus_signed_simple_mean H T MI R hR
    (fun t => (f t).re) (Complex.measurable_re.comp hf) (complex_jacobian_re_integrable R f hJac)
  have hi := torus_signed_simple_mean H T MI R hR
    (fun t => (f t).im) (Complex.measurable_im.comp hf) (complex_jacobian_im_integrable R f hJac)
  have hI : ∀ᶠ j : ℕ in atTop, Integrable (fun X : G.Moduli 1 j (fun _ => 0) =>
      simpleSum H X R f) (wpProbability G 1 j) := by
    filter_upwards [hr.1, hi.1] with j hrj hij
    apply Integrable.re_im_iff.mp
    constructor
    · simpa only [RCLike.re_eq_complex_re, original_simpleSum_re] using hrj
    · simpa only [RCLike.im_eq_complex_im, original_simpleSum_im] using hij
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
  simp only [RCLike.re_eq_complex_re, original_simpleSum_re] at hjr
  simp only [RCLike.im_eq_complex_im, original_simpleSum_im] at hji
  rw [hjr, hji]
  have hc : (j : ℂ) = ((j : ℝ) : ℂ) := by norm_cast
  rw [hc]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.div_ofReal_re, Complex.div_ofReal_im, mul_zero,
      mul_one, add_zero, zero_add, sub_zero]

theorem torus_full_complex_simple_heat_box_mean
    (R : ℝ) (hR : 0 ≤ R) (z : ℂ) (hz : 0 < z.re) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun X : G.Moduli 1 n (fun _ => 0) =>
      simpleSum H X R (complexWaistWeight (fun _ => 0) z)) (wpProbability G 1 n)) ∧
    Tendsto (fun n : ℕ => (∫ X : G.Moduli 1 n (fun _ => 0),
      simpleSum H X R (complexWaistWeight (fun _ => 0) z) ∂wpProbability G 1 n) /
        (n : ℂ)) atTop (𝓝 (∫ L in Icc (0 : ℝ) R,
          complexWaistWeight (fun _ => 0) z L * (L : ℂ) * (criticalPlanarDensity P G L : ℂ))) :=
  torus_complex_simple_mean H T MI R hR
    (complexWaistWeight (fun _ => 0) z)
    (measurable_complexWaistWeight (fun _ => 0) measurable_const z)
    (full_complex_heat_waist_jacobian_integrable R z hz)

end WP.V5.Stage1.RegularizedHeat.CuspDenseTorusSimple
