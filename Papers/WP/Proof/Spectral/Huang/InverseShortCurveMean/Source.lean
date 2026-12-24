import Papers.WP.Proof.Spectral.Huang.InverseShortCurveMean.Count
import Papers.WP.Proof.Spectral.Huang.UniformCuspOrbital.Actual

/-! Actual original one-curve inverse-length expectation, with fixed physical normalization. -/

noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory Filter
open scoped BigOperators ENNReal
namespace WP.V5.Spectral.InverseShort
open WP WP.External WP.V5.Stage1.RegularizedHeat.HeatExpectation
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (Top : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H Top)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A Top)
  (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
  (Slices : ClassicalBorderedSlices W)
  (M : HuangBorderedModuliFamily.{u, v, w} G) (N : NativeBorderedFamilySource Slices M)

include Top MI A AC B W Slices M N in
/-- A single fixed smooth nonnegative test controls the COMPLETE simple count.
The constant is before ALL genus, cusps and inverse-length cutoffs. -/
theorem actual_inverse_short_curve_mean (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, 3 ≤ N0 ∧
      ∀ g : ℕ, N0 ≤ g → ∀ n : ℕ, a * (g : ℝ) ≤ (n : ℝ) →
      ∀ d : ℝ, 0 ≤ d → d ≤ 1 →
        Integrable (fun X : G.Moduli g n (fun _ => 0) => simpleInverseSum (H := H) X d)
          (wpProbability G g n) ∧
        (∫ X : G.Moduli g n (fun _ => 0), simpleInverseSum (H := H) X d
          ∂wpProbability G g n) ≤ C * (n : ℝ) * d := by
  obtain ⟨K, hK, N0, hN0, hmoment⟩ :=
    WP.V5.Spectral.CuspUniform.actual_full_orbital_uniform_first_moment Top MI A AC B W
      Slices M N lowtailBump 2 1 lowtailBump_test lowtailBump.contDiff a ha
  refine ⟨4 * Real.exp 1 * Real.exp 1 * K, by positivity, N0, hN0, ?_⟩
  intro g hg n hn d hd hd1
  have hg3 : 3 ≤ g := hN0.trans hg
  have hgp : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hnp : 0 < (n : ℝ) := (mul_pos ha hgp).trans_le hn
  have hst : Stable g n := by unfold Stable; omega
  have h11 : (g, n) ≠ (1, 1) := by intro h; have he := congrArg Prod.fst h; omega
  have h20 : (g, n) ≠ (2, 0) := by intro h; have he := congrArg Prod.fst h; omega
  obtain ⟨hInt, hbound⟩ := hmoment g hg n hn
  let O := fun X : G.Moduli g n (fun _ => 0) => huangPrimitiveOrbital H X lowtailBump 2
  have ho : ∀ X, 0 ≤ O X := actual_orbital_bump_nonnegative H
  have hO : Integrable O (wpProbability G g n) := by
    have he : O = fun X => (O X / (n : ℝ)) * (n : ℝ) := by
      funext X
      exact (div_mul_cancel₀ _ hnp.ne').symm
    rw [he]
    exact hInt.mul_const _
  have hOm : (∫ X, O X ∂wpProbability G g n) ≤ K * (n : ℝ) := by
    have he : (fun X => |O X / (n : ℝ)|) = fun X => O X / (n : ℝ) := by
      funext X
      exact abs_of_nonneg (div_nonneg (ho X) hnp.le)
    change (∫ X, |O X / (n : ℝ)| ∂wpProbability G g n) ≤ K at hbound
    rw [he, integral_div] at hbound
    exact (div_le_iff₀ hnp).mp hbound
  have hc : (∫⁻ X : G.Moduli g n (fun _ => 0), simpleCountWeight (H := H) X
      ∂wpProbability G g n) ≤ ENNReal.ofReal (Real.exp 1 * K * (n : ℝ)) := by
    calc
      _ ≤ ∫⁻ X, ENNReal.ofReal (Real.exp 1 * O X) ∂wpProbability G g n :=
        lintegral_mono (actual_simple_count_le_orbital H)
      _ = ENNReal.ofReal (Real.exp 1 * ∫ X, O X ∂wpProbability G g n) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hO.const_mul _)
          (Eventually.of_forall (fun X => mul_nonneg (Real.exp_pos 1).le (ho X))),
          integral_const_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have hh := mul_le_mul_of_nonneg_left hOm (Real.exp_pos 1).le
        simpa only [mul_assoc] using hh)
  have hi : (∫⁻ X : G.Moduli g n (fun _ => 0), simpleInverseWeight (H := H) X d
      ∂wpProbability G g n) ≤ ENNReal.ofReal
        ((4 * Real.exp 1 * Real.exp 1 * K) * (n : ℝ) * d) := by
    calc
      _ ≤ ENNReal.ofReal (4 * Real.exp 1 * d) *
          ∫⁻ X, simpleCountWeight (H := H) X ∂wpProbability G g n :=
        inverse_probability_mean_le_count Top MI hst h11 h20 d hd hd1
      _ ≤ ENNReal.ofReal (4 * Real.exp 1 * d) *
          ENNReal.ofReal (Real.exp 1 * K * (n : ℝ)) := mul_le_mul_right hc _
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  have hm := simpleInverseWeight_measurable Top MI (g:=g) (n:=n) d
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi
  have hreal := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  simp only [simpleInverseWeight_toReal] at hreal
  refine ⟨hreal, ?_⟩
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
  have he := integral_toReal (μ := wpProbability G g n) hm.aemeasurable
    (Eventually.of_forall (fun X => by
      unfold simpleInverseWeight
      exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)))
  rw [← he] at ht
  simp only [simpleInverseWeight_toReal, ENNReal.toReal_ofReal (by positivity :
    0 ≤ (4 * Real.exp 1 * Real.exp 1 * K) * (n : ℝ) * d)] at ht
  exact ht

end WP.V5.Spectral.InverseShort
