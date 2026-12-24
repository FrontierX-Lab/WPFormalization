import Papers.WP.Proof.Geometry.ActualExteriorArc.PhysicalLength
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspSeparation
import Papers.WP.Proof.Geometry.DirichletCompactLift
import Mathlib.Topology.MetricSpace.Thickening

/-! Finite-radius localization uses the actual proper quotient metric and
compact original geodesic cuts. Entire cusp tails are not declared compact,
and no first-arc or bad-configuration conclusion is assumed here. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.ExteriorArc
open Set Metric WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge
open WP.Geometry.HyperbolicDirichlet
variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

lemma cut_closed_tube_compact (F : Finset (Classes.Primitive Δ)) (R : ℝ) :
    IsCompact (cthickening R (FiniteCut.cutTrace Δ F)) :=
  (FiniteCut.cutTrace_compact Δ F).cthickening

omit [IsCancelSMul Δ ℍ] in
lemma projected_segment_subset_cut_tube (F : Finset (Classes.Primitive Δ))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ R : ℝ) (hℓ : ℓ ≤ R)
    (hstart : OrbitSurface.projection Δ (a 0) ∈ FiniteCut.cutTrace Δ F) :
    (OrbitSurface.projection Δ ∘ a) '' Icc 0 ℓ ⊆
      cthickening R (FiniteCut.cutTrace Δ F) := by
  rintro _ ⟨t,ht,rfl⟩
  apply mem_cthickening_of_dist_le _ (OrbitSurface.projection Δ (a 0)) _ _ hstart
  have hd := (OrbitSurface.dist_projection_le Δ (a t) (a 0)).trans_eq (ha.dist_eq t 0)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at hd
  exact hd.trans (ht.2.trans hℓ)

lemma exterior_segment_localized (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ FiniteCut.cutOpen Δ F) (a : ℝ → ℍ) (ha : Isometry a)
    (ℓ R : ℝ) (hℓ : ℓ ≤ R)
    (hstart : a 0 ∈ frontier (FiniteCut.pieceDomain Δ F z)) :
    (OrbitSurface.projection Δ ∘ a) '' Icc 0 ℓ ⊆
      cthickening R (FiniteCut.cutTrace Δ F) := by
  apply projected_segment_subset_cut_tube Δ F a ha ℓ R hℓ
  exact FiniteCut.pieceDomain_frontier_subset_cut Δ F z hz hstart

lemma cut_tube_has_true_compact_lift (F : Finset (Classes.Primitive Δ))
    (o : ℍ) (R : ℝ) :
    IsCompact (dirichletLift Δ o (cthickening R (FiniteCut.cutTrace Δ F))) ∧
      OrbitSurface.projection Δ ''
        dirichletLift Δ o (cthickening R (FiniteCut.cutTrace Δ F)) =
          cthickening R (FiniteCut.cutTrace Δ F) := by
  exact ⟨isCompact_dirichletLift Δ o _ (cut_closed_tube_compact Δ F R),
    projection_image_dirichletLift Δ o _⟩

lemma finite_cut_lines_in_localized_lift (F : Finset (Classes.Primitive Δ))
    (o : ℍ) (R : ℝ) :
    {L : Set ℍ | L ∈ FiniteCut.liftLines Δ F ∧
      (L ∩ dirichletLift Δ o (cthickening R (FiniteCut.cutTrace Δ F))).Nonempty}.Finite :=
  FiniteCut.finite_lifts_meeting_compact Δ F _
    (cut_tube_has_true_compact_lift Δ F o R).1

end WP.V5.Stage1.ExteriorArc
