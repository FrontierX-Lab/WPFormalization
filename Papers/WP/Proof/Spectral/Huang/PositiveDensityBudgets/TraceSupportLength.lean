import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.PositiveSupportLength
import Papers.WP.Proof.Spectral.Huang.PositiveDensityBudgets.UniformTrace
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.ActualGeometricTrace

/-! Equation (V.5) for every fixed positive support length with the original cutoff. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.PositiveBudgets
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.AmbientSpectral WP.V5.Spectral CriticalCountProof CriticalMeanProof
open SharpFirstMoment DetectorProof
open MeasureTheory Filter Set
universe u v w z

private theorem trace_scalar_at_length (b : HuangBump) (L : ℝ) (hL : 0 < L)
    (U : ℝ) (hU : 0 ≤ U) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ g n Q : ℕ, 3 ≤ g → (n : ℝ) ≤ U * g → 1 ≤ Q →
      (surfaceArea g n - (n : ℝ) / truncationHeight L Q) * identityTerm b 1 +
        (n : ℝ) * parabolicTerm b 1 L Q ≤ D * (g : ℝ) * (1 + Q) := by
  obtain ⟨C, hC, hpar⟩ := base_parabolic_at_length b L hL
  let J := (4 * Real.pi + 2 * Real.pi * U) * |identityTerm b 1|
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨J + U * C, by positivity, ?_⟩
  intro g n Q hg hnu hQ
  have ha := removed_area_source_bound g n hg _ (truncationHeight_ge_one L Q hL.le)
  have harea : surfaceArea g n - (n : ℝ) / truncationHeight L Q ≤
      (4 * Real.pi + 2 * Real.pi * U) * g := by
    apply ha.2.trans
    linarith only [mul_le_mul_of_nonneg_left hnu (by positivity : 0 ≤ 2 * Real.pi)]
  have hi : (surfaceArea g n - (n : ℝ) / truncationHeight L Q) * identityTerm b 1 ≤
      J * g := by
    apply (mul_le_mul_of_nonneg_left (le_abs_self _) ha.1).trans
    exact (mul_le_mul_of_nonneg_right harea (abs_nonneg _)).trans_eq (by unfold J; ring)
  have hp : (n : ℝ) * parabolicTerm b 1 L Q ≤ U * g * (C * Q) := by
    apply (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
    exact mul_le_mul hnu (hpar Q hQ) (abs_nonneg _) (by positivity)
  exact (add_le_add hi hp).trans (by
    linarith only [show 0 ≤ J * (g : ℝ) * Q by positivity,
      show 0 ≤ U * C * g by positivity])

/-- The fixed function h need only be supported in [-L,L] with L positive.
The length appearing in the actual trace remains that same L for every Q. -/
theorem compact_positive_trace_first_moment_of_support
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (Top : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H Top)
    (A : AmbientRealization H) (AC : AmbientCurveCompatibility A Top)
    (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
    (M : HuangBorderedModuliFamily.{u, v, w} G) (D : ClassicalBorderedWPSource W M)
    (b : HuangBump) (L : ℝ) (hL : 0 < L)
    (hsupp : tsupport (huangBumpConvolution b) ⊆ Icc (-L) L)
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi (0 : ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ g : ℕ, N ≤ g → ∀ n : ℕ,
      (n : ℝ) / (g : ℝ) ∈ K → ∀ Q : ℕ, 1 ≤ Q → ∀ hs : Stable g n,
      Integrable (fun X : G.Moduli g n (fun _ => 0) =>
        WP.V5.AmbientSpectral.actualTrace A B W g n hs X b Q 1 L) (wpProbability G g n) ∧
      (∫ X : G.Moduli g n (fun _ => 0),
        WP.V5.AmbientSpectral.actualTrace A B W g n hs X b Q 1 L ∂wpProbability G g n) ≤
        C * (g : ℝ) * (1 + (Q : ℝ)) := by
  obtain ⟨a, U, ha, hU, hbox⟩ := compact_positive_bounds K hK hpos
  obtain ⟨Z, hZ, htests⟩ := convolution_bounds_at_length b L hL hsupp
  obtain ⟨M₀, hM, N, hN, hbase⟩ :=
    uniform_base_moment Top MI A AC B W M D b L Z htests a U ha hU
  obtain ⟨D₀, hD, hdet⟩ := trace_scalar_at_length b L hL U hU
  refine ⟨D₀ + M₀ + 1, by linarith, N, hN, ?_⟩
  intro g hg n hnk Q hQ hs
  have hg3 := hN.trans hg
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hnu := (div_le_iff₀ hg0).mp (hbox _ hnk).2
  obtain ⟨hn, hi, hbound⟩ := hbase g hg n ((le_div_iff₀ hg0).mp (hbox _ hnk).1) hnu
  let _ : IsProbabilityMeasure (wpProbability G g n) :=
    positive_cusps_probability G g n hs (by omega)
  let d := (surfaceArea g n - (n : ℝ) / truncationHeight L Q) * identityTerm b 1 +
    (n : ℝ) * parabolicTerm b 1 L Q
  have he (X : G.Moduli g n (fun _ => 0)) :
      WP.V5.AmbientSpectral.actualTrace A B W g n hs X b Q 1 L =
        d + huangPrimitiveOrbital H X (huangConvolutionTest b 1) L := by
    have hdeg : (Polynomial.X * (1 : Polynomial ℝ)).natDegree ≤ Q := by simpa using hQ
    have hf : huangPolynomialTest b (Polynomial.X * (1 : Polynomial ℝ)) =
        huangConvolutionTest b 1 := by
      simpa only [mul_one, pow_one] using polynomialTest_X_pow b 1
    have hs1 : HuangTest (huangConvolutionTest b 1) L Z := by
      simpa only [Nat.cast_one, one_mul] using htests 1 le_rfl
    have hQL : L ≤ (Q : ℝ) * L := le_mul_of_one_le_left hL.le (by exact_mod_cast hQ)
    rw [WP.V5.AmbientSpectral.actualTrace, actual_original_geometric_trace A B W g n hs X
      b L Z hL.le hZ htests Q 1 hdeg, hf, ← huangPrimitiveOrbital_cutoff_mono H X _
        hQL hs1.2.2.2.2.2]
  refine ⟨((integrable_const d).add hi).congr (Eventually.of_forall fun X => (he X).symm), ?_⟩
  simp_rw [he]
  rw [integral_add (integrable_const d) hi, integral_const, probReal_univ, one_smul]
  apply (add_le_add (hdet g n Q hg3 hnu hQ)
    ((integral_mono hi hi.abs fun _ => le_abs_self _).trans hbound)).trans
  linarith only [show 0 ≤ M₀ * g * Q by positivity, show 0 ≤ (g : ℝ) * Q by positivity, hg0]

end WP.V5.Spectral.PositiveBudgets
