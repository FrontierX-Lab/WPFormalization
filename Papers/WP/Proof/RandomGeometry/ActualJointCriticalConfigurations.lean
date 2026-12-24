import Papers.WP.Proof.V5.ShortCurves.CriticalStatements
import Papers.WP.Proof.Geometry.ActualModifiedArea.SourceBounds
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCuts

/-! Critical configurations and regularized area on the canonical joint WP family. -/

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

namespace WP.V5.Task2.ShortCurves

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.PantsCluster
open WP.External.ShortBorderedLoopGeometry WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortBorderedPeripheralGeometry WP.External.ShortBorderedSingleCurveGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.Critical MeasureTheory Filter Set
open scoped _root_.Topology ENNReal BigOperators

theorem joint_cusped_tuple_intersection_bound :
    ∀ (r : ℕ) (L : ℝ) (_hL : 0 < L),
    ∃ C : ℕ, ∀ g n : ℕ, WP.Stable g n →
      ∀ X : (G₀).Moduli g n (fun _ => 0), ∀ γ : Fin r → (H₀).Primitive g n X,
      Function.Injective γ → (∀ i, (H₀).simple (γ i)) →
      (∀ i, (H₀).length (γ i) ≤ L) →
      (∀ i j : Fin r, i ≠ j →
        ((((A₀).model g n X).curves.trace ((A₀).primitiveEquiv g n X (γ i))) ∩
          (((A₀).model g n X).curves.trace ((A₀).primitiveEquiv g n X (γ j)))).Finite) ∧
      (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j : Fin r => i < j),
        Nat.card {p : ((A₀).model g n X).surface.Point //
          p ∈ ((A₀).model g n X).curves.trace ((A₀).primitiveEquiv g n X (γ i)) ∩
            ((A₀).model g n X).curves.trace ((A₀).primitiveEquiv g n X (γ j))}) ≤ C :=
  cusped_tuple_intersection_bound A₀ T₀ AC₀

end WP.V5.Task2.ShortCurves

namespace WP.V5.Task2.ShortCurves

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.PantsCluster
open WP.External.ShortBorderedLoopGeometry WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortBorderedPeripheralGeometry WP.External.ShortBorderedSingleCurveGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.Critical MeasureTheory Filter Set
open scoped _root_.Topology ENNReal BigOperators

theorem joint_critical_complex_without_global_segment :
    ∀ (c : ℝ) (_hc : 0 < c),
    FullComplexShortConfigurationsConclusion (A₀) T₀ c :=
  critical_complex_without_global_segment A₀ T₀ AC₀ K₀ μ₀

end WP.V5.Task2.ShortCurves

namespace WP.V5.Task2.ShortCurves

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.PantsCluster
open WP.External.ShortBorderedLoopGeometry WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortBorderedPeripheralGeometry WP.External.ShortBorderedSingleCurveGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.Critical MeasureTheory Filter Set
open scoped _root_.Topology ENNReal BigOperators

theorem joint_critical_skeleton_without_global_segment :
    ∀ (c : ℝ) (_hc : 0 < c) (n : ℕ → ℕ)
    (_hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop (𝓝 c)),
    CriticalJointPoissonLimit T₀ n c :=
  critical_skeleton_without_global_segment A₀ T₀ AC₀ K₀ μ₀ R₀

end WP.V5.Task2.ShortCurves

namespace WP.V5.Spectral.ModifiedArea

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.ModifiedLocalModels WP.V5.Spectral.UniformInjectivity
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.ShortCollarSelection
open WP.V5.Geometry.ConformalNormal WP.V5.AnnularMean

theorem joint_wp_sphere_regularized_bounds :
    ∃ K ε c C : ℝ, 0 < K ∧ 0 < ε ∧ 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
    ∀ hs : WP.Stable 0 n,
    Integrable (fun X => (wpModifiedArea (W₀) hs X).toReal) (wpProbability (G₀) 0 n) ∧
    (∫ X, (wpModifiedArea (W₀) hs X).toReal ∂wpProbability (G₀) 0 n) ≤ C * n ∧
    ∀ X : (G₀).Moduli 0 n (fun _ => 0),
      let M := ((W₀).typeData 0 n hs).sourceCusps X
      letI := M.discrete
      letI := M.free
      (∀ p, |gaussianCurvature (actualWeight M) p| ≤ K) ∧
      ENNReal.ofReal ε ≤ globalInjectivityRadius (actualWeight M) ∧
      ENNReal.ofReal (c * n) ≤ wpModifiedArea (W₀) hs X ∧
      wpModifiedArea (W₀) hs X ≤ ENNReal.ofReal
        (C * n + C * actualSimpleSum ((A₀).model 0 n X) collarDelta (fun L => L⁻¹)) :=
  wp_sphere_regularized_bounds W₀ T₀ μ₀ J₀

end WP.V5.Spectral.ModifiedArea
