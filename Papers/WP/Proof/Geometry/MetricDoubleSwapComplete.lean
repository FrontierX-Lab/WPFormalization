import Papers.WP.Proof.Geometry.ClosedMetricDoubleFibers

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

/-- The actual swap preserves the original glue premetric, including every cross distance. -/
lemma sum_swap_isometry :
    let := Metric.gluePremetric (Φ := (Subtype.val : A → X))
      (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
    Isometry (Sum.swap : X ⊕ X → X ⊕ X) := by
  let := Metric.gluePremetric (Φ := (Subtype.val : A → X))
    (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
  let : UniformSpace (X ⊕ X) := (Metric.gluePremetric (Φ := (Subtype.val : A → X))
    (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe).toUniformSpace
  let : TopologicalSpace (X ⊕ X) :=
    (Metric.gluePremetric (Φ := (Subtype.val : A → X)) (Ψ := (Subtype.val : A → X))
      isometry_subtype_coe isometry_subtype_coe).toUniformSpace.toTopologicalSpace
  apply Isometry.of_dist_eq
  intro x y
  exact Metric.glueDist_swap (Subtype.val : A → X) Subtype.val 0 x y

/-- The canonical original Sum.swap descended through the genuine separation quotient. -/
def swapMap : D → D := by
  letI := Metric.gluePremetric (Φ := (Subtype.val : A → X))
    (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
  letI : UniformSpace (X ⊕ X) := (Metric.gluePremetric (Φ := (Subtype.val : A → X))
    (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe).toUniformSpace
  letI : TopologicalSpace (X ⊕ X) :=
    (Metric.gluePremetric (Φ := (Subtype.val : A → X)) (Ψ := (Subtype.val : A → X))
      isometry_subtype_coe isometry_subtype_coe).toUniformSpace.toTopologicalSpace
  exact SeparationQuotient.map (Sum.swap : X ⊕ X → X ⊕ X)

theorem swapMap_sides : (∀ x : X, swapMap A (L x) = R x) ∧
    (∀ x : X, swapMap A (R x) = L x) := by
  let := Metric.gluePremetric (Φ := (Subtype.val : A → X))
    (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe
  let : UniformSpace (X ⊕ X) := (Metric.gluePremetric (Φ := (Subtype.val : A → X))
    (Ψ := (Subtype.val : A → X)) isometry_subtype_coe isometry_subtype_coe).toUniformSpace
  let : TopologicalSpace (X ⊕ X) :=
    (Metric.gluePremetric (Φ := (Subtype.val : A → X)) (Ψ := (Subtype.val : A → X))
      isometry_subtype_coe isometry_subtype_coe).toUniformSpace.toTopologicalSpace
  constructor <;> intro x
  · exact SeparationQuotient.map_mk (sum_swap_isometry A).uniformContinuous (.inl x)
  · exact SeparationQuotient.map_mk (sum_swap_isometry A).uniformContinuous (.inr x)

theorem swapMap_isometry : Isometry (swapMap A) := by
  have hL : Isometry L := Metric.toGlueL_isometry isometry_subtype_coe isometry_subtype_coe
  have hR : Isometry R := Metric.toGlueR_isometry isometry_subtype_coe isometry_subtype_coe
  have hcross (p q : X) : dist (R p) (L q) = dist (L p) (R q) := by
    rw [dist_comm (R p) (L q), cross_distance, cross_distance]
    congr 1
    funext a
    exact add_comm _ _
  apply Isometry.of_dist_eq
  intro x y
  have hx : x ∈ range L ∪ range R := by rw [whole_cover]; trivial
  have hy : y ∈ range L ∪ range R := by rw [whole_cover]; trivial
  rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hy with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [(swapMap_sides A).1, (swapMap_sides A).1, hR.dist_eq, hL.dist_eq]
  · rw [(swapMap_sides A).1, (swapMap_sides A).2]
    exact hcross a b
  · rw [(swapMap_sides A).2, (swapMap_sides A).1]
    exact (hcross a b).symm
  · rw [(swapMap_sides A).2, (swapMap_sides A).2, hL.dist_eq, hR.dist_eq]

theorem swapMap_involutive : Function.Involutive (swapMap A) := by
  intro w
  have hw : w ∈ range L ∪ range R := by rw [whole_cover]; trivial
  rcases hw with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · rw [(swapMap_sides A).1, (swapMap_sides A).2]
  · rw [(swapMap_sides A).2, (swapMap_sides A).1]

/-- Whole isometry equivalence, with inverse the same actual descended swap. -/
def swap : D ≃ᵢ D where
  toFun := swapMap A
  invFun := swapMap A
  left_inv := swapMap_involutive A
  right_inv := swapMap_involutive A
  isometry_toFun := swapMap_isometry A

/-- All fixed points, not merely the original boundary points, are exactly the glued locus. -/
theorem swap_fixed_set (hA : IsClosed A) : {w : D | swap A w = w} = L '' A := by
  ext w
  constructor
  · intro hw
    have hc : w ∈ range L ∪ range R := by rw [whole_cover]; trivial
    rcases hc with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · have he : R x = L x := by
        simpa only [mem_ofPred_eq, swap, IsometryEquiv.coe_mk, Equiv.coe_fn_mk,
          (swapMap_sides A).1] using hw
      exact ⟨x, ((left_eq_right_iff A hA x x).mp he.symm).2, rfl⟩
    · have he : L x = R x := by
        simpa only [mem_ofPred_eq, swap, IsometryEquiv.coe_mk, Equiv.coe_fn_mk,
          (swapMap_sides A).2] using hw
      exact ⟨x, ((left_eq_right_iff A hA x x).mp he).2, he⟩
  · rintro ⟨x, hx, rfl⟩
    change swapMap A (L x) = L x
    rw [(swapMap_sides A).1]
    exact ((left_eq_right_iff A hA x x).mpr ⟨rfl, hx⟩).symm

/-- Completeness follows from the two ACTUAL complete images and the ENTIRE cover. -/
theorem complete_of_complete [CompleteSpace X] : CompleteSpace D := by
  apply completeSpace_of_isComplete_univ
  rw [← whole_cover A]
  have hL : IsComplete (range L) := (Metric.toGlueL_isometry
    isometry_subtype_coe isometry_subtype_coe).isUniformInducing.isComplete_range
  have hR : IsComplete (range R) := (Metric.toGlueR_isometry
    isometry_subtype_coe isometry_subtype_coe).isUniformInducing.isComplete_range
  exact hL.union hR

end WP.Geometry.MetricDouble
