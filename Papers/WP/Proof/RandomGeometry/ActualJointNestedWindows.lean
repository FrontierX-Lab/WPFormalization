import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapNonstarHistogram
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapNonstarLimit
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeScoreCapShapeMoment
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeScoreMixedLaw
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningMarkedCapLimit
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeMarkedCapNestedGeometry
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CrossoverPhysicalGoodCaps
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CrossoverBMZNativeOpening
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverSingleton
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverNestedMean
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverPairSides
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverPairClassification
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverFactorial
import Papers.WP.Proof.Geometry.CuspOpeningSameChamber
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCapCardinality
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeCrossoverCapMeans
import Papers.WP.Proof.External.GenuineMarkedLengthCut
import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverCapMean
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualDenseCaps
import Papers.WP.Proof.Geometry.ActualFullCollarOnWP
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCuts

/-! Uniform nonstar estimates and the physical crossover count on the joint source. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

namespace WP.V5.DenseCapCount

open Set Filter MeasureTheory WP.External WP.Probability WP.RandomGeometry WP.Analysis
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.NestedPlanarOrbits
open WP.V5.EndpointWaists WP.V5.DenseGeometry WP.V5.DenseShifts WP.V5.DenseScales
open WP.V5.DenseAllrCutCode WP.V5.Stage1.PruningCapScoreComparison
open WP.V5.SourceCuspLabels ProbabilityTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups BigOperators _root_.Topology

local notation "hc₀" => actual_wp_ambient_complete_of_cohomological_comparison I₀ h₀
local notation "col₀" => WP.V5.Stage1.CollarLifted.actual_collar_geometry A₀ T₀ AC₀

theorem joint_remainderCapRectangleMoment_uniform_le_eta
    (ng : ℕ → ℕ) (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0)) (r : ℕ)
    (W M A : ℝ) (hW : 0 ≤ W) (hM : 0 ≤ M) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ g in atTop, ∀ (s t a b : Fin r → ℝ),
      (∀ i, 0 ≤ s i) → (∀ i, t i ≤ W) → (∀ i, b i ≤ M) → (∀ i, A ≤ a i) →
      remainderCapRectangleMoment H₀ T₀ g (ng g) r s t a b ≤ B * denseEta g (ng g) :=
  remainderCapRectangleMoment_uniform_le_eta T₀ col₀ μ₀ ng hn hsub r W M A hW hM hA

theorem joint_remainderCapRectangleMoment_uniform_eventually_le
    (ng : ℕ → ℕ) (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0)) (r : ℕ)
    (W M A : ℝ) (hW : 0 ≤ W) (hM : 0 ≤ M) (hA : 0 < A) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ g in atTop, ∀ (s t a b : Fin r → ℝ), (∀ i, 0 ≤ s i) → (∀ i, t i ≤ W) →
      (∀ i, b i ≤ M) → (∀ i, A ≤ a i) →
        remainderCapRectangleMoment H₀ T₀ g (ng g) r s t a b ≤ δ :=
  remainderCapRectangleMoment_uniform_eventually_le T₀ col₀ μ₀ ng hn hsub r W M A hW hM hA δ hδ

theorem joint_original_native_cap_remainder_mean_uniform_le
    (ng : ℕ → ℕ)
    (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (r : ℕ) (W M lower : ℝ) (hW : 0 ≤ W) (hM : 0 ≤ M) (hlower : 0 < lower) :
    let L (g : ℕ) := W*M / (denseEpsilon g (ng g) * denseS jointTheory g (ng g))
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ g in atTop, ∀ (hg : 1 ≤ g) (s t a b : Fin r → ℝ),
      (∀ i, 0 ≤ s i) → (∀ i, t i ≤ W) → (∀ i, b i ≤ M) → (∀ i, lower ≤ a i) →
      let f (X : (G₀).Moduli g (ng g) (fun _ => 0)) := ∑ q : RootedCutShape r,
        nativeCapRemainderShapeCount A₀ hc₀ T₀ W₀ (actualJointCuspLabels g (ng g)) hg q s t a b
          (L g) X
      Measurable f ∧
        (∫⁻ X, f X ∂wpProbability (G₀) g (ng g)) =
          ENNReal.ofReal (remainderCapRectangleMoment H₀ T₀ g (ng g) r s t a b) ∧
        (∫⁻ X, f X ∂wpProbability (G₀) g (ng g)) ≤ ENNReal.ofReal (B * denseEta g (ng g)) :=
  original_native_cap_remainder_mean_uniform_le A₀ hc₀ T₀ W₀ J₀ μ₀
    ng (fun g => actualJointCuspLabels g (ng g)) col₀ hn hsub
    (fun g => actual_joint_cusp_labels_agree g (ng g)) r W M lower hW hM hlower

theorem joint_original_native_marked_rectangle_count_law
    {d : ℕ} (ng : ℕ → ℕ) (hng : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (s t : Fin d → ℝ≥0) (a b : Fin d → ℝ) (hst : ∀ i, s i ≤ t i)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i)
    (hdis : Pairwise (fun i j => Disjoint
      (Ioc (s i : ℝ) (t i : ℝ) ×ˢ Ioc (a i) (b i)) (Ioc (s j : ℝ) (t j : ℝ) ×ˢ Ioc (a j) (b
        j)))) :
    let scoreMax : ℝ := ∑ i, (t i : ℝ)
    let markMax : ℝ := ∑ i, b i
    LawConverges (fun g => wpProbability (G₀) g (ng g))
      (fun g (X : (G₀).Moduli g (ng g) (fun _ => 0)) =>
        nativeScoreRectangleCountAtLift A₀ hc₀ T₀ scoreMax 0 markMax (fun i => (s i : ℝ)) (fun i
          => (t i : ℝ))
          a b X (chosenAmbientWPLift W₀ g (ng g) X) (actualJointCuspLabels g (ng g) X))
      (productPoissonMeasure (fun i => Real.toNNReal (((t i : ℝ)^2-(s i : ℝ)^2)*
        (capMarkGammaLaw : Measure ℝ).real (Ioc (a i) (b i))))) id :=
  original_native_marked_rectangle_count_law A₀ hc₀ T₀ W₀ J₀ μ₀ col₀ ng hng hsub
    (fun g => actualJointCuspLabels g (ng g)) (fun g => actual_joint_cusp_labels_agree g (ng g))
    s t a b hst ha hab hdis

theorem joint_original_native_marked_cap_poisson
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0)) :
    ∃ Q : ProbabilityMeasure (PointMeasure CapScoreMarkSpace),
      IsPoissonPointProcessLaw CapScoreMarkSpace capScoreMarkIntensity Q ∧
      LawConverges (fun g => wpProbability (G₀) g (n g))
        (fun g (X : (G₀).Moduli g (n g) (fun _ => 0)) => nativeMarkedCapPointAtLift A₀ hc₀ T₀ X
          (chosenAmbientWPLift W₀ g (n g) X) (actualJointCuspLabels g (n g) X)) Q id :=
  (actual_lemma_18_2 n hn hsub).1

open _root_.Classical in
theorem joint_original_native_geometric_nested_mean_le
    (ng : ℕ → ℕ) (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (scores marks : Set ℝ) (hscores : MeasurableSet scores) (W M : ℝ) (hW : 0 ≤ W)
    (hsup : scores ⊆ Iic W) (hmsup : marks ⊆ Iic M) :
    let δ := min 1 (Real.arsinh 1)
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ g in atTop,
      Measurable (fun X : (G₀).Moduli g (ng g) (fun _ => 0) =>
        (Fintype.card (NativeGeometricNestedWindows A₀ hc₀ W₀ (actualJointCuspLabels g (ng g)) X
          δ scores marks) : ℝ≥0∞)) ∧
      (∫⁻ X : (G₀).Moduli g (ng g) (fun _ => 0),
        (Fintype.card (NativeGeometricNestedWindows A₀ hc₀ W₀ (actualJointCuspLabels g (ng g)) X
          δ scores marks) : ℝ≥0∞)
          ∂wpProbability (G₀) g (ng g)) ≤ ENNReal.ofReal (K * denseEta g (ng g)) ∧
      ∀ (X : (G₀).Moduli g (ng g) (fun _ => 0)) (v : Fin 2 → ((A₀).model g (ng g)
        X).curves.Primitive),
        (∃ σ : NativeGeometricNestedWindows A₀ hc₀ W₀ (actualJointCuspLabels g (ng g)) X δ
          scores marks, σ.val.val = v) ↔
        ∃ (L : ℝ) (σ : NativeGeometricNestedWindows A₀ hc₀ W₀ (actualJointCuspLabels g (ng g)) X
          L scores marks), σ.val.val = v :=
  (actual_lemma_18_2 ng hn hsub).2 scores marks hscores W M hW hsup hmsup

theorem joint_original_crossover_cap_count_mean_relative
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c)
    (hCubic : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 c))
    (e : ℝ) (he : 0 < e) (he₁ : e ≤ 1) :
    ∀ᶠ g in atTop,
      let μ := ∫ X : (G₀).Moduli g (n g) (fun _ => 0), (originalCrossoverCapCount H₀ X : ℝ)
        ∂wpProbability (G₀) g (n g)
      (1-e)*crossoverCapIntensity jointTheory g (n g) ≤ μ ∧
        μ ≤ (1+e)^2*crossoverCapIntensity jointTheory g (n g) :=
  original_crossover_cap_count_mean_relative H₀ T₀ μ₀ n hn c hc hCubic e he he₁

theorem joint_original_crossover_cap_count_mean_growth
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c)
    (hCubic : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 c)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ g in atTop,
        let μ := ∫ X : (G₀).Moduli g (n g) (fun _ => 0), (originalCrossoverCapCount H₀ X : ℝ)
          ∂wpProbability (G₀) g (n g)
        a*(Real.log (g : ℝ))^(1/5 : ℝ) ≤ μ ∧ μ ≤ b*(Real.log (g : ℝ))^(1/5 : ℝ) :=
  original_crossover_cap_count_mean_growth H₀ T₀ μ₀ n hn c hc hCubic

theorem joint_original_crossover_cap_count_mean_tendsto_atTop
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c)
    (hCubic : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 c)) :
    Tendsto (fun g => ∫ X : (G₀).Moduli g (n g) (fun _ => 0), (originalCrossoverCapCount H₀ X : ℝ)
      ∂wpProbability (G₀) g (n g)) atTop atTop :=
  original_crossover_cap_count_mean_tendsto_atTop H₀ T₀ μ₀ n hn c hc hCubic

end WP.V5.DenseCapCount
