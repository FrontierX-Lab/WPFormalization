import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshBadLabel
/-! Actual joint WP specialization of the original mean estimate. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.External.HyperbolicPacking
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ActualFilledNormal WP.V5.MeasuredGeometry
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose

local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀
namespace WP.V5.CuspOpening

open WP.V5.Spectral.PlanarCutoffs
open WP.V5.Spectral.CuspAngularNorm
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

open WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.SourceCuspFilling
open Metric WP.Geometry.HyperbolicModel.CutoffSmoothing

set_option maxHeartbeats 3500000 in
-- The canonical topological and integration data must specialize to the same WP source.
open _root_.Classical in
theorem joint_actual_mesh_bad_label_mean :
    ∃ (M : NNReal) (u₀ E Q C₀ : ℝ),
      1 < u₀ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₀ ∧
      ∀ (n : ℕ), 3 ≤ n → ∀ (hs : WP.Stable 0 n) (u : ℝ), u₀ ≤ u →
        meanBadLabelFraction (wpProbability (G₀) 0 n) n (fun X j =>
          let C := ((W₀).typeData 0 n hs).sourceCusps X
          letI := C.discrete
          letI := C.free
          ¬ HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M
            (ENNReal.ofReal (Q*u)) (ENNReal.ofReal (E/Real.log u))) ≤
          ENNReal.ofReal (C₀*resistanceFailureRate u) := by
  exact wp_actual_mesh_bad_label_mean W₀ T₀ μ₀ J₀

set_option maxHeartbeats 3500000 in
-- The bad cusp event is the same intrinsic event under the uniform and fixed label laws.
open _root_.Classical in
theorem joint_actual_mesh_fixed_label :
    ∃ (M : NNReal) (u₀ E Q C₀ : ℝ), 1 < u₀ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₀ ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (hs : WP.Stable 0 (N + 2)) (j : Fin (N + 2)) (u : ℝ), u₀ ≤ u →
    let μ := wpProbability (G₀) 0 (N + 2)
    let bad := {X : (G₀).Moduli 0 (N + 2) (fun _ => 0) |
      let C := ((W₀).typeData 0 (N + 2) hs).sourceCusps X
      let _ := C.discrete
      let _ := C.free
      ¬HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M
        (ENNReal.ofReal (Q * u)) (ENNReal.ofReal (E / Real.log u))}
    NullMeasurableSet bad μ ∧
    ∃ B : Set ((G₀).Moduli 0 (N + 2) (fun _ => 0)), MeasurableSet B ∧ bad ⊆ B ∧
      μ bad = μ B ∧ μ B ≤ ENNReal.ofReal (C₀ * resistanceFailureRate u) := by
  obtain ⟨M, u₀, E, Q, C₀, hu₀, hE, hQ, hC, hmean⟩ := joint_actual_mesh_bad_label_mean
  refine ⟨M, u₀, E, Q, C₀, hu₀, hE, hQ, hC, ?_⟩
  intro N hN hs j u hu μ bad
  obtain ⟨hm, he, B, hB, hsub, hmass⟩ := joint_cusp_failure_eq_uniform N hs j M
    (ENNReal.ofReal (Q * u)) (ENNReal.ofReal (E / Real.log u))
  exact ⟨hm, B, hB, hsub, hmass.symm, (hmass.trans he).le.trans
    (hmean (N + 2) (by omega) hs u hu)⟩

end WP.V5.CuspOpening
