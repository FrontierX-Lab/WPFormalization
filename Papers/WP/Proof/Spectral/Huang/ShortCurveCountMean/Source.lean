import Papers.WP.Proof.Spectral.Huang.InverseShortCurveMean.Classes
import Papers.WP.Proof.Geometry.SimpleSmallWaist.SimpleWeights

/-! Original complete simple-curve count: a quadratic short-length mean and
an explicit all-stable fixed-orbital-moment assembly entry point. -/
noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory Filter
open scoped BigOperators ENNReal
namespace WP.V5.Spectral.ShortCount
open WP WP.External WP.V5.Stage1.RegularizedHeat.HeatExpectation
open WP.V5.Spectral.InverseShort
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)

def simpleCurveCount {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (s : ℝ) : ℝ :=
  ((simpleLengthFamily (H := H) X s).card : ℝ)

theorem count_le_length_mul_inverse {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (s : ℝ) :
    simpleCurveCount H X s ≤ s * simpleInverseSum (H := H) X s := by
  classical
  unfold simpleCurveCount simpleInverseSum
  rw [Finset.mul_sum]
  calc
    _ = ∑ _gamma ∈ simpleLengthFamily (H := H) X s, (1 : ℝ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro gamma hg
      have hlen := ((mem_simpleLengthFamily (H := H) X s gamma).mp hg).1
      have hh : 1 ≤ s / H.length gamma := (one_le_div (H.length_pos gamma)).mpr hlen
      simpa only [mul_one_div] using hh

variable (Top : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H Top)

include Top MI in
theorem simpleCurveCount_measurable {g n : ℕ} (hg : 1 ≤ g) (s : ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => simpleCurveCount H X s) := by
  have hm := WP.V5.Stage1.SmallWaist.simpleSum_real_measurable H Top MI (n := n) hg s
    (fun _ => (1 : ℝ)) measurable_const
  simpa only [WP.V5.Stage1.SimpleFirstMean.simpleSum,
    WP.V5.Stage1.SimpleFirstMean.shortSimpleFamily, simpleLengthFamily, Finset.sum_const,
    nsmul_eq_mul, mul_one, simpleCurveCount] using hm

variable (A : AmbientRealization H) (AC : AmbientCurveCompatibility A Top)
  (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
  (Slices : ClassicalBorderedSlices W)
  (M : HuangBorderedModuliFamily.{u, v, w} G) (N : NativeBorderedFamilySource Slices M)

include Top MI A AC B W Slices M N in
/-- Same complete original catalogue, with C,N before every short cutoff. -/
theorem actual_short_simple_count_mean (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, 3 ≤ N0 ∧
      ∀ g : ℕ, N0 ≤ g → ∀ n : ℕ, a * (g : ℝ) ≤ (n : ℝ) →
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        Integrable (fun X : G.Moduli g n (fun _ => 0) => simpleCurveCount H X s)
          (wpProbability G g n) ∧
        (∫ X : G.Moduli g n (fun _ => 0), simpleCurveCount H X s
          ∂wpProbability G g n) ≤ C * (n : ℝ) * s ^ 2 := by
  obtain ⟨C, hC, N0, hN0, hmain⟩ :=
    actual_inverse_short_curve_mean Top MI A AC B W Slices M N a ha
  refine ⟨C, hC, N0, hN0, ?_⟩
  intro g hg n hn s hs hs1
  obtain ⟨hInv, hbound⟩ := hmain g hg n hn s hs hs1
  have hCount : Integrable (fun X : G.Moduli g n (fun _ => 0) => simpleCurveCount H X s)
      (wpProbability G g n) := by
    apply (hInv.const_mul s).mono'
      (simpleCurveCount_measurable H Top MI (by omega : 1 ≤ g) s).aestronglyMeasurable
    exact Eventually.of_forall (fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ simpleCurveCount H X s by
        unfold simpleCurveCount; positivity)]
      exact count_le_length_mul_inverse H X s)
  refine ⟨hCount, ?_⟩
  calc
    _ ≤ ∫ X : G.Moduli g n (fun _ => 0), s * simpleInverseSum (H := H) X s
        ∂wpProbability G g n := integral_mono hCount (hInv.const_mul s)
      (fun X => count_le_length_mul_inverse H X s)
    _ = s * ∫ X : G.Moduli g n (fun _ => 0), simpleInverseSum (H := H) X s
        ∂wpProbability G g n := integral_const_mul _ _
    _ ≤ s * (C * (n : ℝ) * s) := mul_le_mul_of_nonneg_left hbound hs
    _ = _ := by ring

include Top MI in
/-- An OWN analytic reduction for future bounded-genus suppliers, valid for
ALL stable types allowed by MI. Its input is an actual fixed smooth bump
orbital moment, not a count or inverse-length estimate or new source field. -/
theorem inverse_bound_of_actual_bump_moment {g n : ℕ} (hst : Stable g n)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0)) (K : ℝ)
    (hK : 0 ≤ K)
    (hInt : Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      huangPrimitiveOrbital H X lowtailBump 2) (wpProbability G g n))
    (hMoment : (∫ X : G.Moduli g n (fun _ => 0),
      |huangPrimitiveOrbital H X lowtailBump 2| ∂wpProbability G g n) ≤ K)
    (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) => simpleInverseSum (H := H) X s)
      (wpProbability G g n) ∧
    (∫ X : G.Moduli g n (fun _ => 0), simpleInverseSum (H := H) X s
      ∂wpProbability G g n) ≤ 4 * Real.exp 1 * Real.exp 1 * K * s := by
  have hm := simpleInverseWeight_measurable Top MI (g := g) (n := n) s
  have hc : (∫⁻ X : G.Moduli g n (fun _ => 0), simpleCountWeight (H := H) X
      ∂wpProbability G g n) ≤ ENNReal.ofReal (Real.exp 1 * K) := by
    calc
      _ ≤ ∫⁻ X, ENNReal.ofReal (Real.exp 1 *
          huangPrimitiveOrbital H X lowtailBump 2) ∂wpProbability G g n :=
        lintegral_mono (actual_simple_count_le_orbital H)
      _ = ENNReal.ofReal (Real.exp 1 * ∫ X : G.Moduli g n (fun _ => 0),
          huangPrimitiveOrbital H X lowtailBump 2 ∂wpProbability G g n) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hInt.const_mul _)
          (Eventually.of_forall (fun X => mul_nonneg (Real.exp_pos 1).le
            (actual_orbital_bump_nonnegative H X))), integral_const_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        ((integral_mono hInt hInt.abs (fun X => le_abs_self _)).trans hMoment)
        (Real.exp_pos 1).le)
  have hi : (∫⁻ X : G.Moduli g n (fun _ => 0), simpleInverseWeight (H := H) X s
      ∂wpProbability G g n) ≤ ENNReal.ofReal (4 * Real.exp 1 * Real.exp 1 * K * s) := by
    calc
      _ ≤ ENNReal.ofReal (4 * Real.exp 1 * s) *
          ∫⁻ X, simpleCountWeight (H := H) X ∂wpProbability G g n :=
        inverse_probability_mean_le_count Top MI hst h11 h20 s hs hs1
      _ ≤ ENNReal.ofReal (4 * Real.exp 1 * s) * ENNReal.ofReal (Real.exp 1 * K) :=
        mul_le_mul_right hc _
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi
  have hr := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  simp only [simpleInverseWeight_toReal] at hr
  refine ⟨hr, ?_⟩
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi
  have he := integral_toReal (μ := wpProbability G g n) hm.aemeasurable
    (Eventually.of_forall (fun X => by
      unfold simpleInverseWeight
      exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)))
  rw [← he] at ht
  simpa only [simpleInverseWeight_toReal, ENNReal.toReal_ofReal (by positivity :
    0 ≤ 4 * Real.exp 1 * Real.exp 1 * K * s)] using ht

end WP.V5.Spectral.ShortCount
