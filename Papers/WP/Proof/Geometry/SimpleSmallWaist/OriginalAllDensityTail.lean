import Papers.WP.Proof.Geometry.SimpleSmallWaist.SmallTail
import Papers.WP.Proof.Spectral.Huang.AllGenusShortCurveMean.Density

/-! The original short simple-waist removal in Appendix U, with a single
bound that applies to genus zero, bounded genus, and diverging genus. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

universe u v w z

namespace WP.V5.Stage1.SmallWaist

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Spectral.AllGenusShort WP.V5.Spectral.SimpleOneEdge
open WP.V5.Stage1.SimpleFirstMean Set MeasureTheory Filter
open scoped ENNReal

/-- The actual (L^1) short-waist removal divided by the original cusp
count. The original all-simple length law provides the expectation in
every stable signature, including genus zero. -/
theorem original_all_density_short_waist_removal
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
    (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
    (Slices : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)
    (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hSupp : HasCompactSupport f) (hEven : Function.Even f)
    (alpha : ℝ) (hAlpha : 0 < alpha) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, 3 ≤ N0 ∧
      ∀ g n : ℕ, N0 ≤ n → (g : ℝ) ≤ alpha * (n : ℝ) →
        ∀ d ∈ Icc (0 : ℝ) 1,
          Integrable (fun X => smallStatistic H f d X) (wpProbability G g n) ∧
          (∫ X, smallStatistic H f d X ∂wpProbability G g n) / (n : ℝ) ≤
            C * d^2 * (1 + |Real.log d|) := by
  obtain ⟨B0,hB0,N0,hN0,hDensity⟩ := original_all_density_short_simple_intensity
    T MI A AC B W Slices M N alpha hAlpha
  obtain ⟨K,hK,hJacobian⟩ := small_weight_jacobian_bound f hf hSupp hEven
  let C := Real.exp 1 * B0 * K
  refine ⟨C, by dsimp [C]; positivity, N0,hN0,?_⟩
  intro g n hn hg d hd
  have hn3 := hN0.trans hn
  have hnPos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hStable : Stable g n := by unfold Stable; omega
  have h11 : (g,n) ≠ (1,1) := by
    intro h
    have h := congrArg Prod.snd h
    omega
  have h20 : (g,n) ≠ (2,0) := by
    intro h
    have h := congrArg Prod.snd h
    omega
  let F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (smallWeight f d x)
  have hF : Measurable F :=
    ENNReal.measurable_ofReal.comp (smallWeight_measurable f hf.continuous.measurable d)
  let S (X : G.Moduli g n (fun _ => 0)) := simpleSum H X d F
  have hLaw := actual_wp_simple_length_lintegral_complementary T MI hStable h11 h20 d F hF
  have hMeas : Measurable S := hLaw.1
  have hDensityN (x : ℝ) (hx : x ∈ Icc 0 d) :
      originalSingleCutDensity T g n x ≤ Real.exp 1 * B0 * (n : ℝ) := by
    calc
      _ ≤ Real.exp x * originalSingleCutDensity T g n 0 :=
        ((hDensity g n hn hg).2.1 x hx.1).2
      _ ≤ Real.exp 1 * (B0 * (n : ℝ)) :=
        mul_le_mul (Real.exp_le_exp.mpr (hx.2.trans hd.2)) (hDensity g n hn hg).1
          (originalSingleCutDensity_nonneg T 0) (Real.exp_nonneg 1)
      _ = _ := by ring
  let D := Real.exp 1 * B0 * (n : ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hUpper : (∫⁻ X, S X ∂wpProbability G g n) ≤
      ENNReal.ofReal D * ENNReal.ofReal (K * d^2 * (1 + |Real.log d|)) := by
    change (∫⁻ X, originalSimpleLengthSum (H := H) X d F ∂wpProbability G g n) ≤ _
    rw [hLaw.2]
    calc
      _ ≤ ∫⁻ x in Icc 0 d, ENNReal.ofReal D * (F x * ENNReal.ofReal x) := by
        apply setLIntegral_mono' measurableSet_Icc
        intro x hx
        calc
          F x * ENNReal.ofReal (x * originalSingleCutDensity T g n x) ≤
              F x * ENNReal.ofReal (x * D) :=
            mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_left (hDensityN x hx) hx.1))
          _ = _ := by rw [ENNReal.ofReal_mul hx.1]; ac_rfl
      _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (hJacobian d hd)
  have hProductFinite : ENNReal.ofReal D *
      ENNReal.ofReal (K * d^2 * (1 + |Real.log d|)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hS (X : G.Moduli g n (fun _ => 0)) : (S X).toReal = smallStatistic H f d X :=
    simpleSum_ofReal_toReal H X d _ (smallWeight_nonneg f d)
  have hInt := integrable_toReal_of_lintegral_ne_top hMeas.aemeasurable
    (ne_top_of_le_ne_top hProductFinite hUpper)
  simp_rw [hS] at hInt
  refine ⟨hInt,?_⟩
  have hReal := integral_toReal (μ := wpProbability G g n) hMeas.aemeasurable
    (Eventually.of_forall fun X => lt_top_iff_ne_top.mpr (simpleSum_ofReal_ne_top H X d (smallWeight f d)))
  have hBound := ENNReal.toReal_mono hProductFinite hUpper
  rw [← hReal, ENNReal.toReal_mul, ENNReal.toReal_ofReal hD,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ K * d^2 * (1 + |Real.log d|))] at hBound
  simp_rw [hS] at hBound
  apply (div_le_iff₀ hnPos).mpr
  convert hBound using 1
  dsimp [C,D]
  ring

end WP.V5.Stage1.SmallWaist
