import Papers.WP.Proof.Geometry.ActualFiniteCutMetricDoubleLocal
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.CompleteSeparated

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open Set Metric

namespace WP.Geometry.MetricDouble

variable {X : Type u} [MetricSpace X] (A : Set X) [Nonempty A]
local notation "D" => Metric.GlueSpace (Φ := (Subtype.val : A → X))
  (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
local notation "L" => Metric.toGlueL (Φ := (Subtype.val : A → X))
  (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
local notation "R" => Metric.toGlueR (Φ := (Subtype.val : A → X))
  (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe

/-- The entire actual cross-copy distance is the genuine infimum over the original locus. -/
theorem cross_distance (x y : X) :
    dist (L x) (R y) = ⨅ a : A, dist x a.val + dist y a.val := by
  change (⨅ a : A, dist x a.val + dist y a.val) + 0 = _
  rw [add_zero]

/-- These lower bounds use every boundary point, with no minimizer assumption. -/
theorem cross_distance_lower (x y : X) :
    dist x y ≤ dist (L x) (R y) ∧ infDist x A ≤ dist (L x) (R y) := by
  rw [cross_distance]
  constructor
  · apply le_ciInf
    intro a
    simpa only [dist_comm y a.val] using dist_triangle x a.val y
  · apply le_ciInf
    intro a
    exact (infDist_le_dist_of_mem a.property).trans
      (le_add_of_nonneg_right dist_nonneg)

/-- Closedness excludes every extra identification in the separation quotient. -/
theorem left_eq_right_iff (hA : IsClosed A) (x y : X) :
    L x = R y ↔ x = y ∧ x ∈ A := by
  constructor
  · intro he
    have hzero : dist (L x) (R y) = 0 := by rw [he, dist_self]
    have hb := cross_distance_lower A x y
    have hxy : x = y := eq_of_dist_eq_zero (le_antisymm (hb.1.trans_eq hzero) dist_nonneg)
    have hdist : infDist x A = 0 := le_antisymm (hb.2.trans_eq hzero) infDist_nonneg
    have hnonempty : A.Nonempty := by
      obtain ⟨a⟩ := (inferInstance : Nonempty A)
      exact ⟨a.val, a.property⟩
    exact ⟨hxy, (hA.mem_iff_infDist_zero hnonempty).mpr hdist⟩
  · rintro ⟨rfl, hy⟩
    exact congrFun (Metric.toGlue_commute (Φ := (Subtype.val : A → X))
      (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe) ⟨x, hy⟩

/-- Every point of the actual quotient belongs to one of the two actual copies. -/
theorem whole_cover : range L ∪ range R = (univ : Set D) := by
  ext w
  constructor
  · intro _
    trivial
  · intro _
    refine Quotient.inductionOn w ?_
    intro s
    cases s with
    | inl x => exact Or.inl ⟨x, rfl⟩
    | inr x => exact Or.inr ⟨x, rfl⟩

/-- The whole two-copy intersection is precisely the original glued closed locus. -/
theorem whole_intersection (hA : IsClosed A) :
    range L ∩ range R = L '' A ∧ L '' A = R '' A := by
  have htriangle (a : A) : L a.val = R a.val :=
    congrFun (Metric.toGlue_commute (Φ := (Subtype.val : A → X))
      (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe) a
  constructor
  · ext w
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      exact ⟨x, ((left_eq_right_iff A hA x y).mp hy.symm).2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, x, (htriangle ⟨x, hx⟩).symm⟩
  · ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (htriangle ⟨x, hx⟩).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, htriangle ⟨x, hx⟩⟩

end WP.Geometry.MetricDouble
