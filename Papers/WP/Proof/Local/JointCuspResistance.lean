import Papers.WP.Proof.Local.JointCuspPresmoothing
import Papers.WP.Proof.Local.PlanarSphereLayout
/-! GGN resistance on the actual compactified WP spheres and its
application to the assigned cusp bound in Appendix N.3. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicModel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.ModifiedLocalModels WP.V5.Spectral.UniformInjectivity
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry

set_option maxHeartbeats 1800000 in
-- The curvature and injectivity estimates use two presentations of the same source.
open _root_.Classical in
/-- Resistance comparison on every given admissible mesh of the actual
filled sphere, uniform in the source, the root and the size of the graph. -/
theorem filled_sphere_resistance_count (A L : NNReal) (D : ℝ) (d : ℕ) (hA : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Γ : SurfaceGroup) (n : ℕ) (C : LabelledCuspGeometry Γ n)
      (root : FilledPoint C.lift.group),
      let X := sourcePointed C root
      letI : MetricSpace X := X.metric
      Nonempty (X ≃ₜ WP.Topology.StandardOrientable.model 0 0) →
      ∀ T : ClosedSurfaceTriangulation X A L D,
      letI := T.vertexFinite
      (∀ x, (triangleOneSkeleton T.vertices).degree x ≤ d) → ∀ u : ℝ, 1 ≤ u →
      ((resistanceFailureVertices (triangleOneSkeleton T.vertices) c u).card : ℝ≥0∞) ≤
        ENNReal.ofReal (c⁻¹ * resistanceFailureRate u) * (Fintype.card T.Vertex : ℝ≥0∞) := by
  obtain ⟨K, hK, hcurv⟩ := actual_original_curvature_uniform
  obtain ⟨ε, hε, hi⟩ := actual_uniform_global_injectivity
  obtain ⟨c, hc, hcount⟩ := LocalDistortion.sphere_resistance_count A L D K ε d hA hK.le hε
  refine ⟨c, hc, ?_⟩
  intro Γ n C root X hs
  let _ : MetricSpace X := X.metric
  let _ := C.discrete
  let _ := C.free
  let g := sourceGeometry C root
  have hconn : IsConnected (univ : Set X) := by
    change IsConnected (univ : Set (FilledPoint C.lift.group))
    exact isConnected_univ
  have hinj := (hi Γ n C).le
  have hseg := actual_normal_minimizing_segment_comparison X g hconn ε hε hinj
  refine hcount X g hs ?_ hinj (fun x y => (hseg x y).imp (fun _ h => h.1))
  intro i z hz
  exact hcurv Γ n C (chartBase C i) z hz

end WP.V5.Spectral.PlanarCutoffs

end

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
-- Unfold the physical source and its filled metric in the face incidence condition.
open _root_.Classical in
/-- The assigned-root estimate on any given family of actual triangulations,
with no separate hypothesis on planar graphs. -/
theorem joint_cusp_count_on_mesh (A L : NNReal) (D : ℝ) (hA : 0 < A) (hL : 0 < L) :
    ∃ (K : ℕ) (c B : ℝ), 0 < c ∧ 0 < B ∧ ∀ (n : ℕ), 3 ≤ n → ∀ (hs : WP.Stable 0 n)
      (p : ∀ X, FilledWPSphere (W₀) hs X)
      (T : ∀ X, ClosedSurfaceTriangulation (jointFilledSphere hs X (p X)) A L D),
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
  obtain ⟨d, K, hspec⟩ := actual_degree_and_cusp_assignment A L hA hL
  obtain ⟨c, hc, hcount⟩ := filled_sphere_resistance_count A L D d hA
  obtain ⟨B, hB, hmean⟩ := joint_cusp_failure_comparison K A c hA hc
  refine ⟨K, c, B, hc, hB, ?_⟩
  intro n hn hs p T _inst
  have hp (X) := hspec _ _ (((W₀).typeData 0 n hs).sourceCusps X) (p X) D (T X)
  choose atFace hat hmult using fun X => (hp X).2
  refine ⟨atFace, hat, ?_⟩
  intro u hu
  refine hmean n hn hs p L D T (fun X i => (T X).vertices (atFace X i) 0) hL hmult u hu ?_
  intro X
  have hS : Nonempty (jointFilledSphere hs X (p X) ≃ₜ WP.Topology.StandardOrientable.model 0 0) :=
    wp_filled_sphere WP.Topology.PlanarCaps.actual_closed_planar_boundary_capping W₀ n hs X
  exact hcount _ _ (((W₀).typeData 0 n hs).sourceCusps X) (p X) hS (T X) (hp X).1 u hu

set_option maxHeartbeats 3000000 in
-- The geometric witness specializes to the same WP source at all marked points.
open _root_.Classical in
/-- Both inequalities of the triangulated root count with the ordinary
Bowditch triangulation theorem as sole remaining input. -/
theorem joint_cusp_mesh_count_from_triangulation (hBow : BowditchClosedSurfaceTriangulation) :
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
  obtain ⟨A, L, D, hA, hL, hD, hmesh⟩ := actual_filled_bowditch_triangulation
    actual_normal_minimizing_segment_comparison actual_squared_distance_hessian_comparison hBow
  obtain ⟨K, c, B, hc, hB, hcount⟩ := joint_cusp_count_on_mesh A L D hA hL
  refine ⟨A, L, D, K, c, B, hA, hL, hD, hc, hB, ?_⟩
  intro n hn hs p
  let T (X) : ClosedSurfaceTriangulation (jointFilledSphere hs X (p X)) A L D :=
    Classical.choice (hmesh _ n (((W₀).typeData 0 n hs).sourceCusps X) (p X)).1
  exact ⟨T, hcount n hn hs p T⟩

end WP.V5.Spectral.PlanarCutoffs
