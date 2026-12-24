import Papers.WP.Proof.Geometry.ActualEvenMetricDouble

/-! The actual even quotient folds continuously to its physical reflection
chamber. Both copies have exactly the same folded coordinates. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)
variable (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
variable (hgeo : LocallyGeodesicBoundary C) [Nonempty (boundary Γ C)]

/-- Forgetting the side of the actual metric double is distance nonincreasing
and recovers every point of the original chamber. -/
theorem exists_wallEven_chamberFold (i : BoundaryWall C) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    ∃ F : OrbitSurface (wallEvenSL Γ C o ho) → Space Γ C, LipschitzWith 1 F ∧
      (∀ p, F (wallLeftMap Γ C o ho p) = p) ∧
      (∀ p, F (wallRightMap Γ C o ho i p) = p) := by
  let : DiscreteTopology (wallEvenSL Γ C o ho) := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let L := wallLeftMap Γ C o ho
  let R := wallRightMap Γ C o ho i
  let X := Space Γ C
  let Y := OrbitSurface (wallEvenSL Γ C o ho)
  let f : X ⊕ X → Y := Sum.elim L R
  let q : X ⊕ X → X := Sum.elim id id
  have hF : Function.Surjective f := by
    intro y
    have hy : y ∈ range L ∪ range R := by
      rw [wallMaps_whole_cover Γ C o ho hi hc hconv hgeo i]
      trivial
    rcases hy with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr x, rfl⟩
  have hL : Isometry L :=
    wallOrbitMap_isometry Γ C o ho hi hc hconv hgeo 1 (wallGeneratedGroup Γ C o ho).one_mem
  have hR : Isometry R :=
    wallOrbitMap_isometry Γ C o ho hi hc hconv hgeo (wallReflection C o ho i)
      (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩))
  have hCross (x y : X) : dist x y ≤ dist (L x) (R y) := by
    rw [wallMaps_cross_distance Γ C o ho hi hc hconv hgeo i]
    apply le_ciInf
    intro b
    exact dist_triangle_right x y b.val
  have hContract (x y : X ⊕ X) : dist (q x) (q y) ≤ dist (f x) (f y) := by
    rcases x with x | x <;> rcases y with y | y
    · exact (hL.dist_eq x y).ge
    · exact hCross x y
    · change dist x y ≤ dist (R x) (L y)
      rw [dist_comm x y, dist_comm (R x) (L y)]
      exact hCross y x
    · exact (hR.dist_eq x y).ge
  let F : Y → X := q ∘ Function.surjInv hF
  have hInv := Function.rightInverse_surjInv hF
  have hMatch (x : X ⊕ X) : F (f x) = q x := by
    apply dist_eq_zero.mp
    apply le_antisymm
    · calc
        _ ≤ dist (f (Function.surjInv hF (f x))) (f x) := hContract _ _
        _ = 0 := by rw [hInv (f x), dist_self]
    · exact dist_nonneg
  refine ⟨F, ?_, fun p => hMatch (Sum.inl p), fun p => hMatch (Sum.inr p)⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  calc
    _ ≤ dist (f (Function.surjInv hF x)) (f (Function.surjInv hF y)) := hContract _ _
    _ = _ := by rw [hInv x, hInv y]

end WP.Geometry.HyperbolicModel.ConvexDomain
