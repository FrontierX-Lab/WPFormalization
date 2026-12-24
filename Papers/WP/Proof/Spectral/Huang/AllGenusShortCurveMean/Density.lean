import Papers.WP.Proof.Spectral.Huang.AllGenusShortCurveMean.Count
import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalSimpleLengthLaw
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The complete complementary density and the two original
all-density short-curve means. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v w z

namespace WP.V5.Spectral.AllGenusShort

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.InverseShort WP.V5.Spectral.ShortCount WP.V5.Spectral.SimpleOneEdge
open WP.V5.Stage1.RegularizedHeat.HeatExpectation
open Set MeasureTheory Filter
open scoped ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  {g n : ℕ}

theorem originalSingleCutDensity_nonneg (x : ℝ) :
    0 ≤ originalSingleCutDensity T g n x := by
  unfold originalSingleCutDensity
  apply div_nonneg _ ENNReal.toReal_nonneg
  refine Finset.sum_nonneg fun o _ => mul_nonneg ENNReal.toReal_nonneg ?_
  unfold MulticurveCutData.volumeProduct wpVolume
  exact Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg

/-- Both copies of the length give precisely the original exponential
comparison for the entire separating and nonseparating density. -/
theorem originalSingleCutDensity_interval (x : ℝ) (hx : 0 ≤ x) :
    originalSingleCutDensity T g n 0 ≤ originalSingleCutDensity T g n x ∧
    originalSingleCutDensity T g n x ≤ Real.exp x * originalSingleCutDensity T g n 0 := by
  have hcut (o : T.Orbit g n 1) :
      (T.cut o).volumeProduct G (fun _ => 0) ≤ (T.cut o).volumeProduct G (fun _ => x) ∧
      (T.cut o).volumeProduct G (fun _ => x) ≤
        Real.exp x * (T.cut o).volumeProduct G (fun _ => 0) := by
    let D := T.cut o
    have hzero : D.volumeProduct G (fun _ => 0) =
        ∏ c, cuspVolume G (D.genus c) (D.boundaryCount c) := by
      unfold MulticurveCutData.volumeProduct cuspVolume
      refine Finset.prod_congr rfl fun c _ => ?_
      congr 1
      funext i
      unfold MulticurveCutData.boundaryLengths
      split <;> rfl
    rw [hzero]
    have hb := WP.Critical.CutGraphData.boundaryCount_pos D (by norm_num : 1 ≤ 1) (T.cut_connected o)
    simpa only [Fin.sum_univ_one] using actual_cut_volume_interval G D
      (T.cut_stable o) hb (fun _ => x) (fun _ => hx)
  unfold originalSingleCutDensity
  simp only [max_eq_right hx, max_self]
  constructor
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun o _ =>
      mul_le_mul_of_nonneg_left (hcut o).1 ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  · rw [← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ ENNReal.toReal_nonneg
    apply Finset.sum_le_sum
    intro o _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hcut o).2 ENNReal.toReal_nonneg

private theorem simpleCutDensity_integrableOn (s : ℝ) (hs : 0 ≤ s) :
    IntegrableOn (fun x => x * originalSingleCutDensity T g n x) (Icc 0 s) := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 s)
  let _ : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  apply (integrable_const (μ := μ) (s * (Real.exp s * originalSingleCutDensity T g n 0))).mono'
    (measurable_id.mul (originalSingleCutDensity_measurable T g n)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
  have h0 := originalSingleCutDensity_nonneg T (g := g) (n := n) x
  change ‖x * originalSingleCutDensity T g n x‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1 h0)]
  refine mul_le_mul hx.2 ((originalSingleCutDensity_interval T (g := g) (n := n) x hx.1).2.trans ?_) h0 hs
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.2)
    (originalSingleCutDensity_nonneg T (g := g) (n := n) 0)

include MI in
private theorem actual_short_count_integral_eq_density (hst : Stable g n)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (s : ℝ) (hs : 0 ≤ s)
    (hInt : Integrable (fun X : G.Moduli g n (fun _ => 0) => simpleCurveCount H X s)
      (wpProbability G g n)) :
    (∫ X, simpleCurveCount H X s ∂wpProbability G g n) =
      ∫ x in Icc 0 s, x * originalSingleCutDensity T g n x := by
  classical
  have hL := (actual_wp_simple_length_lintegral_complementary T MI hst h11 h20
    s (fun _ => 1) measurable_const).2
  have hC (X : G.Moduli g n (fun _ => 0)) : originalSimpleLengthSum (H := H) X s (fun _ => 1) =
      ENNReal.ofReal (simpleCurveCount H X s) := by
    simp [originalSimpleLengthSum, simpleCurveCount, simpleLengthFamily]
  simp_rw [hC, one_mul] at hL
  have hp (X : G.Moduli g n (fun _ => 0)) : 0 ≤ simpleCurveCount H X s := by
    unfold simpleCurveCount
    positivity
  have hR := simpleCutDensity_integrableOn T (g := g) (n := n) s hs
  have hPos : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Icc 0 s)]
      fun x => x * originalSingleCutDensity T g n x := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
    exact mul_nonneg hx.1 (originalSingleCutDensity_nonneg T x)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hp),
    ← ofReal_integral_eq_lintegral_ofReal hR hPos] at hL
  have he := congrArg ENNReal.toReal hL
  rwa [ENNReal.toReal_ofReal (integral_nonneg hp),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hPos)] at he

variable (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
  (Slices : ClassicalBorderedSlices W)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)

include MI A AC B W Slices M N in
/-- The original uniform count, inverse-length mean and complementary
factor for all genera on the same WP surface family. -/
theorem original_all_density_short_simple_intensity (alpha : ℝ) (hAlpha : 0 < alpha) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, 3 ≤ N0 ∧
      ∀ g n : ℕ, N0 ≤ n → (g : ℝ) ≤ alpha * (n : ℝ) →
        originalSingleCutDensity T g n 0 ≤ C * (n : ℝ) ∧
        (∀ x : ℝ, 0 ≤ x → originalSingleCutDensity T g n 0 ≤ originalSingleCutDensity T g n x ∧
          originalSingleCutDensity T g n x ≤ Real.exp x * originalSingleCutDensity T g n 0) ∧
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          Integrable (fun X => simpleCurveCount H X s) (wpProbability G g n) ∧
          Integrable (fun X => simpleInverseSum (H := H) X s) (wpProbability G g n) ∧
          (∫ X, simpleCurveCount H X s ∂wpProbability G g n) =
            (∫ x in Icc 0 s, x * originalSingleCutDensity T g n x) ∧
          (∫ X, simpleCurveCount H X s ∂wpProbability G g n) ≤ C * (n : ℝ) * s^2 ∧
          (∫ X, simpleInverseSum (H := H) X s ∂wpProbability G g n) ≤ C * (n : ℝ) * s := by
  obtain ⟨C,hC,Nc,hNc,hCount⟩ := actual_short_simple_count_mean_all_genera H T MI A AC B W Slices M N
    (1/alpha) (one_div_pos.mpr hAlpha)
  obtain ⟨D,_hD,Nd,_hNd,hInv⟩ := actual_inverse_short_curve_mean_all_genera T MI A AC B W Slices M N
    (1/alpha) (one_div_pos.mpr hAlpha)
  let K := max (2*C) D
  refine ⟨K, (by dsimp [K]; positivity), max Nc Nd, hNc.trans (le_max_left _ _),?_⟩
  intro g n hN hDensity
  have hn3 := hNc.trans ((le_max_left Nc Nd).trans hN)
  have hst : Stable g n := by unfold Stable; omega
  have h11 : (g,n) ≠ (1,1) := by
    intro h
    have hn := congrArg Prod.snd h
    omega
  have h20 : (g,n) ≠ (2,0) := by
    intro h
    have hn := congrArg Prod.snd h
    omega
  have hden : (1/alpha) * (g : ℝ) ≤ (n : ℝ) := by
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ hAlpha).mpr (by simpa [mul_comm] using hDensity)
  have hCountg := hCount g n ((le_max_left Nc Nd).trans hN) hden
  have hInvg := hInv g n ((le_max_right Nc Nd).trans hN) hden
  have hLaw (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) :=
    actual_short_count_integral_eq_density T MI hst h11 h20 s hs (hCountg s hs hs1).1
  have hI : IntegrableOn (fun x : ℝ => x * originalSingleCutDensity T g n 0) (Icc 0 1) :=
    (continuous_id.mul continuous_const).integrableOn_Icc
  have lower : originalSingleCutDensity T g n 0 / 2 ≤
      ∫ x in Icc (0:ℝ) 1, x * originalSingleCutDensity T g n x := by
    have he : (∫ x in Icc (0:ℝ) 1, x * originalSingleCutDensity T g n 0) =
        originalSingleCutDensity T g n 0 / 2 := by
      rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, integral_id]
      ring
    rw [← he]
    apply integral_mono_ae hI (simpleCutDensity_integrableOn T 1 zero_le_one)
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
    exact mul_le_mul_of_nonneg_left (originalSingleCutDensity_interval T x hx.1).1 hx.1
  rw [← hLaw 1 zero_le_one le_rfl] at lower
  have hCount1 := (hCountg 1 zero_le_one le_rfl).2
  simp only [one_pow, mul_one] at hCount1
  have hR0 : originalSingleCutDensity T g n 0 ≤ (2*C)*(n:ℝ) := by
    linarith [lower.trans hCount1]
  have hKN := mul_le_mul_of_nonneg_right (le_max_left (2*C) D) (Nat.cast_nonneg n)
  refine ⟨hR0.trans hKN, fun x hx => originalSingleCutDensity_interval T x hx,?_⟩
  intro s hs hs1
  have hCK : C ≤ K := (by linarith : C ≤ 2*C).trans (le_max_left _ _)
  have hDK : D ≤ K := le_max_right _ _
  refine ⟨(hCountg s hs hs1).1, (hInvg s hs hs1).1, hLaw s hs hs1,
    (hCountg s hs hs1).2.trans ?_, (hInvg s hs hs1).2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK (Nat.cast_nonneg n)) (sq_nonneg s)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDK (Nat.cast_nonneg n)) hs

end WP.V5.Spectral.AllGenusShort
