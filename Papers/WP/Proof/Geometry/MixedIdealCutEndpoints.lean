import Papers.WP.Proof.Geometry.ActualFiniteCutTruncatedCoreGeometry
import Papers.WP.Proof.Geometry.ActualIdealCutEndpoints
import Papers.WP.Proof.Geometry.KleinVerticalSideTails

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.CircularSectors
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.EuclideanConvexFan WP.Geometry.HyperbolicCusps

variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f)) (c : ℂ) (hc : c ∈ interior (affineRegion f))
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)

include hcompact in
/-- A true cyclic chord, using its existing nonconstant supporting contact. -/
theorem mem_mixed_cyclic_chord_of_orientation_zero
    (i : Fin (affineVertices f).card) (w : ℂ) (hw : w ∈ affineRegion f)
    (hs : orient (orderedAffineVertex f c hc i)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)) w = 0) :
    w ∈ segment ℝ (orderedAffineVertex f c hc i)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)) := by
  classical
  let := Fintype.ofFinite ι
  let a := orderedAffineVertex f c hc i
  let b := orderedAffineVertex f c hc (finRotate (affineVertices f).card i)
  let e := cyclicTrueFace f hcompact c hc i
  let k := trueFaceRep f e
  have hk := trueFaceRep_spec f e
  have he : affineContact f k = segment ℝ a b :=
    hk.2.2.trans (cyclicTrueFace_spec f hcompact c hc i)
  have ha : f k a = 0 := ((he.symm ▸ left_mem_segment ℝ a b) : a ∈ affineContact f k).2
  have hb : f k b = 0 := ((he.symm ▸ right_mem_segment ℝ a b) : b ∈ affineContact f k).2
  have hfc : 0 < orientedFacetAffine a b c := by
    rw [orientedFacetAffine_apply]
    exact orderedAffineVertex_center_left f hcompact c hc i
  obtain ⟨t, ht, hprop⟩ := affine_zero_pair_proportional (orientedFacetAffine a b)
    (f k) c a b (orderedAffineVertex_ne_center f c hc i)
    (orderedAffineVertex_gap_im_pos f hcompact c hc i).ne'
    (by rw [orientedFacetAffine_apply, orient_self_left])
    (by rw [orientedFacetAffine_apply, orient_self_right]) ha hb hfc.ne'
    (supporting_value_at_center_neg f k hk.1 c hc).ne
  have hz : f k w = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left ht
    rw [← hprop, orientedFacetAffine_apply]
    exact hs
  rw [← he]
  exact ⟨hw, hz⟩

include hcompact hsub in
/-- The actual level cuts lie on the two OPEN neighboring chords of the given polygon.
The real high strip and forbidden-set separation are exactly the previously proved ones. -/
theorem mixed_ideal_cut_endpoints
    (i : MixedIdealIndex f c hc) (P : SL(2, ℝ)) (q δ : ℝ) (hq : q ≠ 0) (hδ : 0 < δ)
    (hpole : orderedAffineVertex f c hc i =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ P) Complex.I)
    (hstrip : ∀ x : ℍ, actualHorocycleHeight q δ ≤ (P⁻¹ • x).im →
      (klein x ∈ affineRegion f ↔ mixedIdealLeft f c hc i P ≤ (P⁻¹ • x).re ∧
        (P⁻¹ • x).re ≤ mixedIdealRight f c hc i P))
    (havoid : Disjoint (actualClosedCuspCap P (actualHorocycleHeight q δ))
      (mixedIdealForbidden f c hc i)) :
    let Y := actualHorocycleHeight q δ
    let hY := actualHorocycleHeight_pos q δ hq hδ
    let zL := framedHorocyclePoint P Y hY (mixedIdealLeft f c hc i P)
    let zR := framedHorocyclePoint P Y hY (mixedIdealRight f c hc i P)
    klein zL ∈ affineRegion f ∧ klein zR ∈ affineRegion f ∧
      klein zL ∈ openSegment ℝ (orderedAffineVertex f c hc i)
        (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)) ∧
      klein zR ∈ openSegment ℝ
        (orderedAffineVertex f c hc ((finRotate (affineVertices f).card).symm i))
        (orderedAffineVertex f c hc i) := by
  classical
  dsimp only
  let Y := actualHorocycleHeight q δ
  let hY := actualHorocycleHeight_pos q δ hq hδ
  let p := orderedAffineVertex f c hc
  let next := finRotate (affineVertices f).card
  let zL := framedHorocyclePoint P Y hY (mixedIdealLeft f c hc i P)
  let zR := framedHorocyclePoint P Y hY (mixedIdealRight f c hc i P)
  have hlr := (exists_mixed_ideal_corner_high_strip f hcompact c hc hsub i P hpole).1
  have hzL : klein zL ∈ affineRegion f := (hstrip zL (by simp [zL, Y])).mpr (by
    simpa [zL] using (show mixedIdealLeft f c hc i P ≤ mixedIdealLeft f c hc i P ∧
      mixedIdealLeft f c hc i P ≤ mixedIdealRight f c hc i P from ⟨le_rfl, hlr.le⟩))
  have hzR : klein zR ∈ affineRegion f := (hstrip zR (by simp [zR, Y])).mpr (by
    simpa [zR] using (show mixedIdealLeft f c hc i P ≤ mixedIdealRight f c hc i P ∧
      mixedIdealRight f c hc i P ≤ mixedIdealRight f c hc i P from ⟨hlr.le, le_rfl⟩))
  have hn (j) : ‖p j‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using
      hsub (orderedAffineVertex_extreme f c hc j).1
  have hL : klein zL ∈ segment ℝ (p i) (p (next i)) :=
    mem_mixed_cyclic_chord_of_orientation_zero f hcompact c hc i _ hzL
      (framedHorocyclePoint_on_support P (p i) (p (next i)) (hn _) (hn _)
        (orderedAffineVertex_adjacent_ne f hcompact c hc i).symm hpole Y hY)
  have hR : klein zR ∈ segment ℝ (p (next.symm i)) (p i) := by
    have hh := mem_mixed_cyclic_chord_of_orientation_zero f hcompact c hc
      (next.symm i) (klein zR) hzR
    suffices hhR : klein zR ∈ segment ℝ (p (next.symm i)) (p (next (next.symm i))) by
      simpa only [next.apply_symm_apply] using hhR
    apply hh
    change orient (p (next.symm i)) (p (next (next.symm i))) (klein zR) = 0
    rw [next.apply_symm_apply, orient_reverse]
    exact neg_eq_zero.mpr (framedHorocyclePoint_on_support P (p i) (p (next.symm i))
      (hn _) (hn _) (fun he => (affine_neighbor_indices_distinct f hcompact c hc i).1
        (orderedAffineVertex_injective f c hc he)) hpole Y hY)
  have hne (x : ℍ) (hx : (P⁻¹ • x).im = Y) (j) (hj : j ≠ i.val) : klein x ≠ p j := by
    intro he
    have hm : klein x ∈ actualClosedCuspCap P Y := subset_closure ⟨x, hx.ge, rfl⟩
    apply disjoint_left.mp havoid hm
    exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j, hj⟩, mem_singleton_iff.mpr he⟩))
  have hni (x : ℍ) : klein x ≠ p i := by
    intro he
    have hh := klein_norm_lt_one x
    rw [he, i.property] at hh
    exact (lt_irrefl (1 : ℝ)) hh
  refine ⟨hzL, hzR, mem_openSegment_of_ne_left_right (hni zL).symm
    (hne zL (by simp [zL, Y]) (next i) ?_).symm hL,
    mem_openSegment_of_ne_left_right (hne zR (by simp [zR, Y]) (next.symm i)
      (affine_neighbor_indices_distinct f hcompact c hc i).1).symm (hni zR).symm hR⟩
  intro he
  exact orderedAffineVertex_adjacent_ne f hcompact c hc i (congrArg p he).symm

end WP.Geometry.HyperbolicModel.ConvexDomain
