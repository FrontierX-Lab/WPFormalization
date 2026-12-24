import Papers.WP.Proof.Geometry.ActualFiniteCutSideMates
import Papers.WP.Proof.Geometry.ActualCompactConvexClosedSeamOrientation
import Papers.WP.Proof.Geometry.ActualPairedChordOrder

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.EuclideanConvexFan

/-- Actual inverse whole-side image forces the cyclic endpoint SWAP. The original
comparison puts the second site across the side; true SL orientation excludes preservation. -/
theorem relative_seam_endpoints_reverse
    (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] (o : ℍ)
    {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
    (hcompact : IsCompact (affineRegion f)) (hc : klein o ∈ interior (affineRegion f))
    (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
    (i j : Fin (affineVertices f).card) (γ : Γ) (hγ : γ ≠ 1)
    (ha : kleinDistanceForm o (γ • o) (orderedAffineVertex f (klein o) hc i) = 0)
    (hb : kleinDistanceForm o (γ • o)
      (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card i)) = 0)
    (himage : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ⁻¹ : Γ) : SL(2, ℝ))) ''
      segment ℝ (orderedAffineVertex f (klein o) hc i)
        (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card i)) =
      segment ℝ (orderedAffineVertex f (klein o) hc j)
        (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card j))) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ⁻¹ : Γ) : SL(2, ℝ)))
        (orderedAffineVertex f (klein o) hc i) =
      orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card j) ∧
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ⁻¹ : Γ) : SL(2, ℝ)))
        (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card i)) =
      orderedAffineVertex f (klein o) hc j := by
  let p := orderedAffineVertex f (klein o) hc
  let next := finRotate (affineVertices f).card
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((γ⁻¹ : Γ) : SL(2, ℝ))
  let u := kleinAction g (p i)
  let v := kleinAction g (p (next i))
  have hnorm (k) : ‖p k‖ ≤ 1 := by
    have hm := hsub (orderedAffineVertex_extreme f (klein o) hc k).1
    simpa only [mem_closedBall, dist_zero_right] using hm
  have him : segment ℝ u v = segment ℝ (p j) (p (next j)) := by
    rw [← kleinAction_image_segment_closed g (p i) (p (next i)) (hnorm i) (hnorm (next i))]
    exact himage
  have hu : u ∈ affineRegion f := by
    have hm : u ∈ segment ℝ (p j) (p (next j)) := him.subset (left_mem_segment ℝ _ _)
    exact (convex_affineRegion f).segment_subset
      (orderedAffineVertex_extreme f (klein o) hc j).1
      (orderedAffineVertex_extreme f (klein o) hc (next j)).1 hm
  have hv : v ∈ affineRegion f := by
    have hm : v ∈ segment ℝ (p j) (p (next j)) := him.subset (right_mem_segment ℝ _ _)
    exact (convex_affineRegion f).segment_subset
      (orderedAffineVertex_extreme f (klein o) hc j).1
      (orderedAffineVertex_extreme f (klein o) hc (next j)).1 hm
  have hA := (mem_extremePoints_iff_forall_segment.mp
    (orderedAffineVertex_extreme f (klein o) hc j)).2 u hu v hv
    (him.symm.subset (left_mem_segment ℝ _ _))
  have hB := (mem_extremePoints_iff_forall_segment.mp
    (orderedAffineVertex_extreme f (klein o) hc (next j))).2 u hu v hv
    (him.symm.subset (right_mem_segment ℝ _ _))
  have hperm : (u = p j ∧ v = p (next j)) ∨ (u = p (next j) ∧ v = p j) := by
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · exact False.elim (orderedAffineVertex_adjacent_ne f hcompact (klein o) hc j
        (hA.symm.trans hB))
    · exact Or.inl ⟨hA, hB⟩
    · exact Or.inr ⟨hB, hA⟩
    · exact False.elim (orderedAffineVertex_adjacent_ne f hcompact (klein o) hc j
        (hA.symm.trans hB))
  obtain ⟨t, ht, he⟩ := compact_cyclic_comparison_orientation Γ o f hcompact hc i γ hγ ha hb
  have hsite : γ • o ≠ o := fun h => hγ (IsCancelSMul.eq_one_of_smul h)
  have hneg : orient (p i) (p (next i)) (klein (γ • o)) < 0 := by
    rw [he]
    exact mul_neg_of_neg_of_pos ht (kleinDistanceForm_at_site_pos o _ hsite)
  have hnegative := (slKlein_orient_negative_iff ((γ⁻¹ : Γ) : SL(2, ℝ))
    (p i) (p (next i)) (klein (γ • o)) (hnorm i) (hnorm (next i))
    (klein_norm_lt_one (γ • o)).le).mpr hneg
  rw [kleinAction_klein] at hnegative
  change orient u v (klein (γ⁻¹ • (γ • o))) < 0 at hnegative
  rw [inv_smul_smul] at hnegative
  rcases hperm with hsame | hreverse
  · rw [hsame.1, hsame.2] at hnegative
    exact False.elim ((orderedAffineVertex_center_left f hcompact (klein o) hc j).not_ge
      hnegative.le)
  · exact hreverse

end WP.Geometry.HyperbolicModel.ConvexDomain
