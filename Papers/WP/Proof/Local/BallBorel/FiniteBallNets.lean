import Papers.WP.Proof.Geometry.CompactFiniteApproximation
import Papers.WP.Proof.Local.BallBorel.QuotientCoordinates
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! Fixed finite nets in the upstairs ball and the corresponding measurable
finite distributions of the actual Dirichlet area. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped UpperHalfPlane NNReal

namespace WP.V5.Local.BallBorel

open WP.V5.Local WP.V5.Local.Representation

/-- A deterministic finite net including the original root, with a Borel
choice of nearby point for every point of the closed upstairs ball. -/
theorem exists_closedBall_finite_net (r : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (centers : Fin (n+1) → closedBall UpperHalfPlane.I (r : ℝ))
      (assign : closedBall UpperHalfPlane.I (r : ℝ) → Fin (n+1)),
      centers 0 = ⟨UpperHalfPlane.I, mem_closedBall_self r.property⟩ ∧
      Measurable assign ∧ ∀ z, dist z (centers (assign z)) < ε := by
  exact WP.V5.MeasuredGeometry.exists_borel_finite_net
    (⟨UpperHalfPlane.I, mem_closedBall_self r.property⟩ : closedBall UpperHalfPlane.I (r : ℝ)) hε

/-- Hyperbolic area on the fixed upstairs closed ball, using exactly the
original Dirichlet domain of the varying group. -/
def dirichletBallArea (Γ : SurfaceGroup) (r : ℝ≥0) :
    Measure (closedBall UpperHalfPlane.I (r : ℝ)) :=
  ((volume : Measure ℍ).restrict (dirichletDomain Γ)).comap Subtype.val

theorem measurable_dirichletBallArea (r : ℝ≥0) :
    Measurable (fun Γ : SurfaceGroup => dirichletBallArea Γ r) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [dirichletBallArea, comap_subtype_coe_apply isClosed_closedBall.measurableSet]
  exact (Measure.measurable_coe
    ((MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet).measurableSet_image.mpr hs)).comp
      measurable_dirichletVolume

theorem dirichletBallArea_univ (Γ : SurfaceGroup) (r : ℝ≥0) :
    dirichletBallArea Γ r univ = area Γ (ambientClosedBall Γ r) := by
  rw [dirichletBallArea, comap_subtype_coe_apply isClosed_closedBall.measurableSet,
    image_univ, Subtype.range_coe, native_ambientClosedBall_area]

instance (Γ : SurfaceGroup) (r : ℝ≥0) : IsFiniteMeasure (dirichletBallArea Γ r) := by
  constructor
  rw [dirichletBallArea_univ, native_ambientClosedBall_area]
  rw [Measure.restrict_apply isClosed_closedBall.measurableSet]
  exact (measure_mono Set.inter_subset_left).trans_lt
    (isCompact_closedBall UpperHalfPlane.I (r : ℝ)).measure_lt_top

/-- For any fixed finite measurable partition of the upstairs ball, all cell
weights of the original Dirichlet area are jointly Borel in the group. -/
theorem measurable_dirichletBallArea_map {n : ℕ} (r : ℝ≥0)
    (assign : closedBall UpperHalfPlane.I (r : ℝ) → Fin n) (hAssign : Measurable assign) :
    Measurable (fun Γ : SurfaceGroup => (dirichletBallArea Γ r).map assign) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [Measure.map_apply hAssign hs]
  exact (Measure.measurable_coe (hAssign hs)).comp (measurable_dirichletBallArea r)

end WP.V5.Local.BallBorel
