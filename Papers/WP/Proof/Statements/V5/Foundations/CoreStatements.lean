import Papers.WP.Proof.Weighted.V5Foundations.ActualInactiveSplitSquareRoot
import Papers.WP.Proof.Comparison.V5Foundations.MarkedHarmonic.ActualMarkedHarmonicNormalization
import Papers.WP.Proof.Weighted.V5Foundations.ActualSourceLabelEntropy
import Papers.WP.Proof.Intersection.V5Foundations.ActualAllGenusShiftedKdV
import Papers.WP.Proof.Intersection.V5Foundations.ActualPositiveRecursionDetermination
import Papers.WP.Proof.Volumes.V5Foundations.ActualOneCuspLeading
import Papers.WP.Proof.Volumes.V5Foundations.ActualPrefactorModelDifferential
import Papers.WP.Proof.Volumes.V5Foundations.ActualPrefactorCancellation
import Papers.WP.Proof.Analysis.V5Foundations.ActualRootActionDifferentials
import Papers.WP.Proof.Analysis.V5Foundations.ActualKernelMomentDifferentials
import Papers.WP.Proof.Volumes.V5Foundations.ActualAllMarkingTransport
import Papers.WP.Proof.Analysis.V5Foundations.ActualHarmonicVariance
import Papers.WP.Proof.Intersection.V5Foundations.ActualPositivePolynomial
import Papers.WP.Proof.Intersection.V5Foundations.ActualPrimitiveString
import Papers.WP.Proof.Volumes.V5Foundations.ActualBoundaryProbability
import Papers.WP.Proof.Comparison.V5Foundations.ActualCoreComplements
import Papers.WP.Proof.Comparison.V5Foundations.ActualHarmonicModelScaling
import Papers.WP.Proof.Comparison.V5Foundations.ActualOneBoundaryComparison
import Papers.WP.Proof.Statements
import Papers.WP.Proof.Volumes.GrowingBoundaryMoments
import Papers.WP.Proof.Marked.NormalizedModel
import Papers.WP.Proof.Analysis.ThetaDifferential
import Papers.WP.Proof.Weighted.LabelSum
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! Missing exact source components for the numerical PsiTheory realization.
No geometric realization is asserted. All constants retain their source
uniformity; no paper-new estimate is assumed as an input field. -/
noncomputable section
namespace WP.V5.Task2.Foundations
open Set Filter Asymptotics MeasureTheory
open scoped _root_.Topology BigOperators

/-- Blueprint v5:claim:kernel-polynomial-homogeneity. A genuine finite
multivariate polynomial in the actual theta variables, with positive coefficients
and the exact complexity as its homogeneous degree. -/
theorem amplitude_kernel_polynomial (P : PsiTheory) (g : ℕ) (d : List ℕ)
    (hs : Stable g d.length) (hn : 1 ≤ d.length) (hd : d.sum ≤ dimension g d.length) :
    ∃ Q : MvPolynomial ℕ ℝ, (∀ m, 0 ≤ Q.coeff m) ∧
      Q.IsHomogeneous (complexity g d.length) ∧
      ∀ Y ∈ Icc (0:ℝ) y₀, MvPolynomial.eval (theta Y) Q = normalized P g d Y := by
  exact WP.V5.FoundationsPolynomialProof.amplitude_kernel_polynomial_proved P g d hs hn hd

/-- Blueprint v5:claim:positive-recursion-determination. This is uniqueness
among arrays satisfying the stated recursion and bases. These are hypotheses on
an arbitrary comparison candidate, not fields asserting new results for the
actual geometric objects. Positivity and continuity are associated separately. -/
theorem positive_recursion_unique (P : PsiTheory) (Y : ℝ) (hY : Y ∈ Icc 0 y₀)
    (U : ℕ → List ℤ → ℝ)
    (hzero : ∀ g ds, (¬ Stable g ds.length ∨ (∃ k ∈ ds, k < 0) ∨
      3*(g:ℤ)-3+ds.length < ds.sum) → U g ds = 0)
    (hperm : ∀ g ds es, ds.Perm es → U g ds = U g es)
    (hbase₀ : U 0 [0,0,0] = 1) (hbase₁ : U 1 [1] = 1/8)
    (hbase₂ : U 1 [0] = theta Y 1/8)
    (hrec : ∀ g pivot d, 2 ≤ complexity g (d.length+1) →
      (pivot::d).sum ≤ dimension g (d.length+1) →
      U g ((pivot:ℤ)::d.map Int.ofNat) = candidatePositiveRHS U g pivot d Y) :
    ∀ g ds, 1 ≤ ds.length → U g ds = normInt P g ds Y := by
  exact WP.V5.FoundationsRecursionProof.positive_recursion_unique_proved P Y hY U hzero hperm hbase₀ hbase₁ hbase₂ hrec

/-- The actual product weights from the sinh(L/2)/(L/2) normalization. -/
def boundaryProductProbability (n : ℕ) (L : Fin n → ℝ) (d : Fin n → ℕ) : ℝ :=
  boundaryDegreeWeight n L d / ∏ i, boundaryFactor 0 (L i)

/-- Blueprint v5:claim:boundary-probability-weights. Normalization and the
coordinate and total degree moments refer to the actual independent product
series. The volume identity itself is associated with the existing polynomial
and profile normalization theorems. -/
theorem boundary_probability_moments (n : ℕ) (hn : 1 ≤ n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (∀ d, 0 ≤ boundaryProductProbability n L d) ∧
    HasSum (boundaryProductProbability n L) 1 ∧
    (∀ i : Fin n,
      Summable (fun d => (d i:ℝ)*((d i:ℝ)+1)*boundaryProductProbability n L d) ∧
      (∑' d, (d i:ℝ)*((d i:ℝ)+1)*boundaryProductProbability n L d) ≤ (L i)^2/8) ∧
    (∀ d : Fin n → ℕ,
      ((∑ i, d i):ℝ)*(((∑ i, d i):ℕ)+1) ≤
        (n:ℝ)*∑ i, (d i:ℝ)*((d i:ℝ)+1)) := by
  exact WP.V5.FoundationsPrimitiveProof.boundary_probability_moments_proved n hn L hL

/-- Blueprint v5:eq:H33. Exact square-root dependence on the smaller label
allocation, retaining validity of both children and the original clipped weight. -/
theorem inactive_split_weight_sqrt (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ g pivot : ℕ, ∀ d : List ℕ, 2 ≤ g →
      (pivot::d).sum ≤ dimension g (d.length+1) →
      ∀ g₁ : ℕ, g₁ ≤ g → ∀ I ⊆ Finset.range d.length,
      let e₁ := selectedNat d I
      let e₂ := selectedNat d ((Finset.range d.length) \ I)
      ∀ u v : ℕ, Stable g₁ (e₁.length+1) → Stable (g-g₁) (e₂.length+1) →
        (u::e₁).sum ≤ dimension g₁ (e₁.length+1) →
        (v::e₂).sum ≤ dimension (g-g₁) (e₂.length+1) →
        clippedWeight c (u::e₁)*clippedWeight c (v::e₂)/clippedWeight c (pivot::d) ≤
          C*Real.sqrt (((I.card:ℝ)+2)*complexity g (d.length+1)) /
            Real.sqrt ((inactive d).choose (inactive e₁)) := by
  exact WP.V5.FoundationsInactiveSplitProof.inactive_split_weight_sqrt_proved c hc

/-- Blueprint v5:eq:H36. The source sqrt(k+1) factor, not the weaker linear
factor of the existing entropy helper; both displayed bounds are retained. -/
theorem active_label_entropy_sqrt :
    ∃ C : ℝ, 0 < C ∧ ∀ I R N k s : ℕ, 2*k ≤ N →
      I+R ≤ N → 3*R ≤ 2*N → s ≤ k →
      let ξ := (k:ℝ)/(N-k:ℕ)
      weightedLabelSum I R s/(N.choose k:ℝ) ≤
        C*Real.sqrt ((k:ℝ)+1)*ξ^(k-s)*Real.rpow (1+ξ) (-(N:ℝ)/6) ∧
      C*Real.sqrt ((k:ℝ)+1)*ξ^(k-s)*Real.rpow (1+ξ) (-(N:ℝ)/6) ≤
        C*Real.sqrt ((k:ℝ)+1)*Real.exp (-(k:ℝ)/6) := by
  exact WP.V5.FoundationsLabelEntropyProof.active_label_entropy_sqrt_proved

/-- Blueprint v5:eq:H43. Actual H0 coefficients and the source WP scaling. -/
def wpHarmonicModel (g : ℕ) (d : List ℕ) : ℝ :=
  4^d.sum*3^(complexity g d.length)*Real.Gamma (complexity g d.length)/(4:ℝ)^g *
    (2*Real.pi^2)^(deficit g d)*
      realCoeff (fun z => (H 0 z)⁻¹^(complexity g d.length)) (deficit g d)

theorem wp_harmonic_model_scaling (g : ℕ) (d : List ℕ)
    (hs : Stable g d.length) (hd : d.sum ≤ dimension g d.length) :
    wpHarmonicModel g d = 4^(dimension g d.length)*model g d 0 := by
  exact WP.V5.FoundationsProof.wp_harmonic_model_scaling_proved g d hs hd

/-- Blueprint v5:eq:H44. All one-boundary degrees and one pair of constants,
under the original numerical intersection realization. -/
theorem one_boundary_bracket_comparison (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 1 ≤ G ∧ ∀ g ≥ G, ∀ k : ℕ, k ≤ 3*g-2 →
      Real.exp (-C*(Real.log ((g:ℝ)+1))^2) ≤ mixedBracket P g [k]/wpHarmonicModel g [k] ∧
      mixedBracket P g [k]/wpHarmonicModel g [k] ≤ Real.exp (C*Real.sqrt g) := by
  exact WP.V5.FoundationsProof.one_boundary_bracket_comparison_proved P

/-- Blueprint v5:eq:PF2, including the independent moment normalization. -/
theorem harmonic_variance_moment_identity (Y : ℝ) (hY : Y ∈ Icc 0 y₀) :
    harmonicVariance Y = 15/4-(iteratedDeriv 2 (barH Y) 1).re/(barH Y 1).re ∧
      harmonicVariance Y = 1/(2*A Y*Theta Y) := by
  exact WP.V5.FoundationsVarianceProof.harmonic_variance_moment_identity_proved Y hY

/-- Blueprint v5:eq:PF9. Exact derivatives on the half-open physical interval,
including the analytic extension at zero. -/
theorem root_action_derivatives (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    deriv r Y = -(Theta Y+2) ∧ deriv (fun t => Real.log (Z t)) Y = -1/(A Y*r Y) := by
  exact WP.V5.FoundationsDifferentialProof.root_action_derivatives_proved Y hY

/-- Blueprint v5:eq:PF10. These are exact derivatives, not derivatives of
pointwise asymptotic error terms. -/
theorem kernel_moment_derivatives (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    deriv (fun t => Real.log (Theta t)) Y = deriv a Y/a Y+(2*Theta Y+1-2*moment₁ Y)/r Y ∧
    deriv (fun t => Real.log (A t)) Y = (3*Theta Y/2+3-1/A Y)/r Y-deriv a Y/a Y := by
  exact WP.V5.FoundationsDifferentialProof.kernel_moment_derivatives_proved Y hY

/-- Blueprint v5:eq:PF11. The primitive identity is exact. The error constant
and genus threshold precede every point in the physical parameter interval. -/
theorem prefactor_transport_cancellation (P : PsiTheory) :
    (∀ p : ℕ, ∀ Y ∈ Ico (0:ℝ) y₀,
      transportBeta p Y/(A Y*r Y) =
        (1/2:ℝ)*deriv (fun t => Real.log (A t*Theta t)) Y +
          (p:ℝ)/2*deriv (fun t => Real.log (r t)) Y) ∧
    (∀ p : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G,
      ∀ Y ∈ Ico (0:ℝ) y₀,
        |deriv (fun t => Real.log (markedF P g p (XR t)/markedModel g p t)) Y| ≤
          C/((complexity g p:ℝ)*A Y*r Y)) := by
  exact WP.V5.FoundationsPrefactorProof.prefactor_transport_cancellation_proved P

/-- Blueprint v5:eq:PF16. The first normalization is exact; only the
comparison with the harmonic model has a fixed-p inverse-complexity error.
The latter uses the actual continuous normalized model at the endpoint. -/
theorem marked_harmonic_normalization :
    (∀ g p : ℕ, Stable g p → ∀ Y ∈ Ico (0:ℝ) y₀,
      a Y^(complexity g p)*r Y^(dimension g p)*markedModel g p Y =
        normalizedMarkedModel g p Y) ∧
    (∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G,
      ∀ Y ∈ Icc (0:ℝ) y₀,
        |normalizedMarkedModel g p Y/model g (List.replicate p 0) Y-1| ≤
          C/(complexity g p:ℝ)) := by
  exact WP.V5.FoundationsMarkedHarmonicProof.marked_harmonic_normalization_proved

/-- Blueprint v5:eq:PF17, with the exact Gamma and pi normalizations.
The numerical volumeModel still needs actual WP identification. -/
theorem one_cusp_wp_leading (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G,
      |volumeModel P g 1 /
        (Real.Gamma (2*(g:ℝ)-1)*(4*Real.pi^2)^(2*g-2)/Real.sqrt (Real.pi*g))-1| ≤
          C*Real.log ((g:ℝ)+1)/(g:ℝ) := by
  exact WP.V5.FoundationsOneCuspProof.one_cusp_wp_leading_proved P

/-- Blueprint v5:eq:primitive-string. The stable tail excludes the exceptional
initial dilaton value, which is stated explicitly. Signed negative-degree
children are omitted by the positive-degree condition. -/
theorem primitive_string_dilaton (P : PsiTheory) :
    (∀ g : ℕ, ∀ d : List ℕ, Stable g d.length →
      pureC P g (0::d) = ∑ j ∈ Finset.range d.length,
        if 0 < d[j]! then
          (2*(d[j]!:ℝ)+1)/(3*((complexity g (d.length+1):ℝ)-1))*
            pureC P g (d.set j (d[j]!-1)) else 0) ∧
    (∀ g : ℕ, ∀ d : List ℕ, Stable g d.length → pureC P g (1::d) = pureC P g d) ∧
    pureC P 1 [1] = 1/6 := by
  exact WP.V5.FoundationsPrimitiveProof.primitive_string_dilaton_proved P


/-- The source label parameter is defined without subtracting natural numbers. -/
def amplitudeLabelParameter (d : List ℕ) : ℕ := 2*d.sum+d.length

theorem amplitude_label_dimension_identity (g : ℕ) (d : List ℕ)
    (hs : Stable g d.length) (hd : d.sum ≤ dimension g d.length) :
    amplitudeLabelParameter d+2*deficit g d = 3*complexity g d.length := by
  exact WP.V5.FoundationsProof.amplitude_label_dimension_identity_proved g d hs hd

/-- Blueprint v5:eq:PF8 includes p=0 for stable unmarked genera. -/
theorem marked_log_transport_all_markings (P : PsiTheory) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G, ∀ Y ∈ Ico (0:ℝ) y₀,
      |A Y*r Y*deriv (fun t => Real.log (markedF P g p (XR t))) Y -
        ((complexity g p:ℝ)+transportBeta p Y)| ≤ C/(complexity g p:ℝ) := by
  exact WP.V5.FoundationsTransportProof.marked_log_transport_all_markings_proved P p

/-- Blueprint v5:eq:TL14 for every stable genus, with the negative-genus
handle contribution explicitly zero. Nat subtraction alone would give the
wrong genus-zero term at g=0. -/
theorem shifted_kdv_all_stable_genera (P : PsiTheory) (g p : ℕ)
    (hp : 2 ≤ p) (hs : Stable g p) (Y : ℝ) (hY : Y ∈ Icc 0 y₀) :
    normalized P g (1::List.replicate (p-1) 0) Y =
      (if g=0 then 0 else normalized P (g-1) (List.replicate (p+2) 0) Y/4) +
      3/2*∑ j ∈ Finset.range (g+1), ∑ s ∈ Finset.range (p-1),
        ((p-2).choose s:ℝ)*normalized P j (List.replicate (s+2) 0) Y *
          normalized P (g-j) (List.replicate (p-s) 0) Y := by
  exact WP.V5.FoundationsAllGenusKdVProof.shifted_kdv_all_stable_genera_proved P g p hp hs Y hY

/-- Blueprint v5:eq:TL17, with the source negative-genus zero convention. -/
theorem constant_one_genus_exchange_all_stable (P : PsiTheory) (g p : ℕ)
    (hp : 2 ≤ p) (hs : Stable g p) (Y : ℝ) (hY : Y ∈ Icc 0 y₀) :
    (if g=0 then 0 else W P (g-1) (p+2) Y) ≤ W P g p Y := by
  exact WP.V5.FoundationsProof.constant_one_genus_exchange_all_stable_proved P g p hp hs Y hY

end WP.V5.Task2.Foundations
