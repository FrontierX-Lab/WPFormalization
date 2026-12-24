import Papers.WP.Proof.Geometry.GeodesicMetricReflection
import Papers.WP.Proof.Geometry.CompactConvexSurfaceBoundaryCharts

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

/-- The existing affine support has the sign of the original hyperbolic framed coordinate. -/
lemma orientedAxis_halfspace (P : SL(2, ℝ)) (o y : ℍ) :
    centerOrientedAffine (boundaryAxisAffine P) (klein o) (klein y) ≤ 0 ↔
      y ∈ frameHalfspace P (decide (boundaryAxisAffine P (klein o) < 0)) := by
  classical
  obtain ⟨k, hk, he⟩ := FiniteCut.boundaryAffine_positive_factor P y
  by_cases hneg : boundaryAxisAffine P (klein o) < 0
  · simp only [centerOrientedAffine, ite_eq_left hneg, decide_eq_true hneg, frameHalfspace,
      ↓reduceIte, mem_ofPred_eq, he]
    constructor
    · intro h
      by_contra hn
      have hp := mul_pos hk (lt_of_not_ge hn)
      linarith
    · exact mul_nonpos_of_nonneg_of_nonpos hk.le
  · simp only [centerOrientedAffine, ite_eq_right hneg, decide_eq_false hneg, frameHalfspace,
      Bool.false_eq_true, ↓reduceIte, ContinuousAffineMap.neg_apply, neg_nonpos,
      mem_ofPred_eq, he]
    constructor
    · intro h
      by_contra hn
      exact (mul_neg_of_pos_of_neg hk (lt_of_not_ge hn)).not_ge h
    · exact mul_nonneg hk.le

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ)

/-- An actual metric halfball germ on the same original quotient, including its whole
projection image. The reflected upstairs halfball really completes the ball. -/
theorem exists_metric_boundary_germ (hInv : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (x : ℍ) (hx : x ∈ frontier C) :
    ∃ (P : SL(2, ℝ)) (r : ℝ) (left : Bool), 0 < r ∧
      x ∈ range (conjugateAxis P) ∧ range (conjugateAxis P) ⊆ frontier C ∧
      (∀ y ∈ ball x r, y ∈ C ↔ y ∈ frameHalfspace P left) ∧
      (∀ y ∈ ball x r, y ∈ frontier C ↔ y ∈ range (conjugateAxis P)) ∧
      Isometry (fun y : ↥(ball x r ∩ C) => restrictedProjection Γ C ⟨y.val, y.property.2⟩) ∧
      range (fun y : ↥(ball x r ∩ C) => restrictedProjection Γ C ⟨y.val, y.property.2⟩) =
        ball (restrictedProjection Γ C ⟨x, hc.frontier_subset hx⟩) r ∧
      (ball x r ∩ C) ∪ frameReflection P '' (ball x r ∩ C) = ball x r ∧
      (ball x r ∩ C) ∩ frameReflection P '' (ball x r ∩ C) =
        ball x r ∩ range (conjugateAxis P) := by
  classical
  obtain ⟨P, s, hs, hxP, hP, _hneg, _hzero, _hsupport, hhalf⟩ :=
    exists_actual_boundary_halfplane_germ C o hc hconv ho hgeo x hx
  obtain ⟨t, ht⟩ := hxP
  obtain ⟨U, hU, hxU, hfront⟩ := boundaryLine_local C hgeo P hP t
  rw [ht] at hxU
  have hxP : x ∈ range (conjugateAxis P) := ⟨t, ht⟩
  have hopen : IsOpen (klein ⁻¹' ball (klein x) s ∩ U) :=
    (isOpen_ball.preimage continuous_klein).inter hU
  obtain ⟨b, hb, hsub⟩ := Metric.mem_nhds_iff.mp
    (hopen.mem_nhds ⟨mem_ball_self hs, hxU⟩)
  obtain ⟨a, ha, hi⟩ := OrbitSurface.exists_ball_projection_isometry Γ x
  let r := min a b
  let left := decide (boundaryAxisAffine P (klein o) < 0)
  have hr : 0 < r := lt_min ha hb
  have hsmall (y : ℍ) (hy : y ∈ ball x r) : y ∈ ball x b :=
    ball_subset_ball (min_le_right a b) hy
  have hmatch (y : ℍ) (hy : y ∈ ball x r) : y ∈ C ↔ y ∈ frameHalfspace P left := by
    have hK := (hsub (hsmall y hy)).1
    have hmem : y ∈ C ↔ klein y ∈ klein '' C := by
      exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨v, hv, he⟩ => klein_injective he ▸ hv⟩
    rw [hmem, hhalf _ hK]
    exact orientedAxis_halfspace P o y
  have hmetric : Isometry (fun y : ↥(ball x r ∩ C) =>
      restrictedProjection Γ C ⟨y.val, y.property.2⟩) := by
    apply Isometry.of_dist_eq
    intro y z
    change dist (OrbitSurface.projection Γ y.val) (OrbitSurface.projection Γ z.val) =
      dist y.val z.val
    exact hi.dist_eq ⟨y.val, ball_subset_ball (min_le_left a b) y.property.1⟩
      ⟨z.val, ball_subset_ball (min_le_left a b) z.property.1⟩
  have himage : range (fun y : ↥(ball x r ∩ C) =>
      restrictedProjection Γ C ⟨y.val, y.property.2⟩) =
        ball (restrictedProjection Γ C ⟨x, hc.frontier_subset hx⟩) r := by
    ext p
    constructor
    · rintro ⟨y, rfl⟩
      exact (OrbitSurface.dist_projection_le Γ y.val x).trans_lt y.property.1
    · intro hp
      rw [← image_restricted_ball Γ C hInv ⟨x, hc.frontier_subset hx⟩ r] at hp
      obtain ⟨y, hy, he⟩ := hp
      exact ⟨⟨y.val, hy, y.property⟩, he⟩
  have hA : ball x r ∩ C = ball x r ∩ frameHalfspace P left := by
    ext y
    exact and_congr_right (fun hy => hmatch y hy)
  have hdouble := frameReflection_halfballs P x hxP r left
  rw [← hA] at hdouble
  refine ⟨P, r, left, hr, hxP, hP, hmatch, ?_, hmetric, himage,
    hdouble.1, hdouble.2⟩
  intro y hy
  have hyU := (hsub (hsmall y hy)).2
  exact ⟨fun h => (hfront.subset ⟨hyU, h⟩).2, fun h => hP h⟩

end WP.Geometry.HyperbolicModel.ConvexDomain
