import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningMarkedCapLimit
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeMarkedCapNestedGeometry

/-! The marked caps and the geometric nested pairs of Lemma 18.2 on the actual WP family. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking MeasureTheory Set Filter
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.NestedPlanarOrbits WP.V5.Stage1.PruningCapScoreComparison
open WP.V5.SourceCuspLabels WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.DenseShifts
open WP.Probability WP.RandomGeometry
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups _root_.Classical _root_.Topology

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "hc₀" => actual_wp_ambient_complete_of_cohomological_comparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀

set_option maxHeartbeats 3000000 in
-- Both lifts use the same coherent choice at each point of the common WP source.
/-- The original cusp labels on every nonempty slice of the actual WP family. -/
def actualJointCuspLabels (g n : ℕ) (X : (G₀).Moduli g n (fun _ => 0)) :
    Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W₀ g n X).group :=
  actualCanonicalWPWindowCuspLabels I₀ h₀ g n (ambientModelStable A₀ hc₀ X) X

set_option maxHeartbeats 3000000 in
-- The model presentation and the lift reduce through the actual comparison.
/-- These are the original peripheral labels, with conjugation and inversion allowed. -/
theorem actual_joint_cusp_labels_agree (g n : ℕ) (hs : Stable g n) :
    SourceLabelsAgreeAtLift A₀ hc₀ W₀ (chosenAmbientWPLift W₀ g n)
      (actualJointCuspLabels g n) hs :=
  actual_canonical_WP_window_source_labels I₀ h₀ g n hs

set_option maxHeartbeats 3500000 in
-- The geometric cap process and both integration inputs are on the same measured family.
/-- The marked Poisson process and the uniform nested-pair bound use the same physical caps. -/
theorem actual_lemma_18_2 (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0)) :
    (∃ Q : ProbabilityMeasure (PointMeasure CapScoreMarkSpace),
      IsPoissonPointProcessLaw CapScoreMarkSpace capScoreMarkIntensity Q ∧
      LawConverges (fun g => wpProbability G₀ g (n g))
        (fun g (X : (G₀).Moduli g (n g) (fun _ => 0)) => nativeMarkedCapPointAtLift A₀ hc₀ T₀ X
          (chosenAmbientWPLift W₀ g (n g) X) (actualJointCuspLabels g (n g) X)) Q id) ∧
    ∀ (scores marks : Set ℝ), MeasurableSet scores → ∀ W M : ℝ, 0 ≤ W →
      scores ⊆ Iic W → marks ⊆ Iic M →
      let δ := min 1 (Real.arsinh 1)
      ∃ K : ℝ, 0 < K ∧ ∀ᶠ g in atTop,
        Measurable (fun X => (Fintype.card (NativeGeometricNestedWindows A₀ hc₀ W₀
          (actualJointCuspLabels g (n g)) X δ scores marks) : ℝ≥0∞)) ∧
        (∫⁻ X, (Fintype.card (NativeGeometricNestedWindows A₀ hc₀ W₀
          (actualJointCuspLabels g (n g)) X δ scores marks) : ℝ≥0∞) ∂wpProbability G₀ g (n g)) ≤
          ENNReal.ofReal (K * denseEta g (n g)) ∧
        ∀ (X : (G₀).Moduli g (n g) (fun _ => 0))
          (v : Fin 2 → ((A₀).model g (n g) X).curves.Primitive),
          (∃ σ : NativeGeometricNestedWindows A₀ hc₀ W₀
            (actualJointCuspLabels g (n g)) X δ scores marks, σ.val.val = v) ↔
          ∃ (L : ℝ) (σ :
            NativeGeometricNestedWindows A₀ hc₀ W₀
              (actualJointCuspLabels g (n g)) X L scores marks),
            σ.val.val = v := by
  obtain ⟨_, _, _, _, C, MI, _, J, _⟩ := actual_joint_wp_cut_source
  let β := fun g => actualJointCuspLabels g (n g)
  have hβ := fun g => actual_joint_cusp_labels_agree g (n g)
  constructor
  · exact original_native_marked_cap_poisson (A := A₀) (hc := hc₀) (T := T₀)
      («W₀» := W₀) (Slices := J) (C := C) (MI := MI) n hn hsub β hβ
  · exact original_native_geometric_nested_mean_le (A := A₀) (hc := hc₀) (T := T₀)
      («W₀» := W₀) (Slices := J) (MI := MI) n hn hsub β hβ

end WP.V5.GenuineChildCut
