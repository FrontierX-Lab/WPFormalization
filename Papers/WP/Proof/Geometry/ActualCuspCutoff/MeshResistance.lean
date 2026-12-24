import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshActual
import Papers.WP.Proof.Local.JointCuspResistance
/-! Root counts with actual weighted triangulations. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.External.HyperbolicPacking
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ActualFilledNormal WP.V5.MeasuredGeometry
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.SourceCuspFilling
open Set MeasureTheory
open scoped ENNReal
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀

namespace WP.V5.Spectral.PlanarCutoffs

set_option maxHeartbeats 3000000 in
-- The geometric witness specializes to the same WP source at all marked points.
open _root_.Classical in
theorem actual_joint_cusp_mesh_count :
    ∃ (A L : NNReal) (D : ℝ) (K : ℕ) (c B : ℝ),
      0 < A ∧ 0 < L ∧ 0 < D ∧ 0 < c ∧ 0 < B ∧
      ∀ (n : ℕ), 3 ≤ n → ∀ (hs : WP.Stable 0 n) (p : ∀ X, FilledWPSphere (W₀) hs X),
      ∃ T : ∀ X, ClosedSurfaceTriangulation (jointFilledSphere hs X (p X)) A L D,
      let _ (X : (G₀).Moduli 0 n (fun _ => 0)) : Fintype (T X).Vertex := (T X).vertexFinite
      ∃ atFace : ∀ X, Fin n → (T X).Face,
        (∀ X i, let C := ((W₀).typeData 0 n hs).sourceCusps X
          newPoint C.lift.group (sourceCuspEquiv C (C.labels i)) ∈
          range (realizedTriangleFace (T X).vertices (T X).homeomorph (atFace X i))) ∧
        ∀ u : ℝ, 1 ≤ u →
        let bad := fun X => resistanceFailureVertices (triangleOneSkeleton (T X).vertices) c u
        let rate := ENNReal.ofReal (c⁻¹ * resistanceFailureRate u)
        let cost := (n : ℝ≥0∞)⁻¹ * (((K : ℝ≥0∞) * rate) *
          ∫⁻ X, (Fintype.card (T X).Vertex : ℝ≥0∞) ∂wpProbability (G₀) 0 n)
        meanBadLabelFraction (wpProbability (G₀) 0 n) n
          (fun X i => (T X).vertices (atFace X i) 0 ∈ bad X) ≤ cost ∧
        cost ≤ ENNReal.ofReal (3 / ((A : ℝ)⁻¹ ^ 2 * (Real.sqrt 3 / 4)) *
          B * (K * c⁻¹) * resistanceFailureRate u) := by
  obtain ⟨A, L, D, hA, hL, hD, hmesh⟩ := actual_filled_uniform_triangulation
  obtain ⟨K, c, B, hc, hB, hcount⟩ := joint_cusp_count_on_mesh A L D hA hL
  refine ⟨A, L, D, K, c, B, hA, hL, hD, hc, hB, ?_⟩
  intro n hn hs p
  let T (X) : ClosedSurfaceTriangulation (jointFilledSphere hs X (p X)) A L D :=
    Classical.choice (hmesh _ n (((W₀).typeData 0 n hs).sourceCusps X) (p X)).1
  exact ⟨T, hcount n hn hs p T⟩

end WP.V5.Spectral.PlanarCutoffs
