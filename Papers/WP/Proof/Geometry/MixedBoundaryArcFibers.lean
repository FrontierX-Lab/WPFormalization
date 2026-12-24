import Papers.WP.Proof.Geometry.MixedTruncatedFrontier

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric unitInterval _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps
open WP.Topology.CyclicArcCircle

variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (c : ℂ) (hc : c ∈ interior (affineRegion f))
variable (P : MixedIdealIndex f c hc → SL(2, ℝ)) (q : MixedIdealIndex f c hc → ℝ)
variable (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ)
variable (hcompact : IsCompact (affineRegion f))
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
variable (hpole : ∀ i : MixedIdealIndex f c hc, orderedAffineVertex f c hc i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
variable (hstrip : ∀ i : MixedIdealIndex f c hc, ∀ x : ℍ,
  actualHorocycleHeight (q i) δ ≤ ((P i)⁻¹ • x).im →
    (klein x ∈ affineRegion f ↔ mixedIdealLeft f c hc i (P i) ≤ ((P i)⁻¹ • x).re ∧
      ((P i)⁻¹ • x).re ≤ mixedIdealRight f c hc i (P i)))
variable (havoid : ∀ i : MixedIdealIndex f c hc,
  Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
    (mixedIdealForbidden f c hc i))
variable (hdisj : Pairwise (fun i k : MixedIdealIndex f c hc => Disjoint
  (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
  (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))
variable (B : MixedIdealIndex f c hc → ℝ)
variable (hhigh : ∀ i, B i < actualHorocycleHeight (q i) δ)
variable (hBstrip : ∀ i : MixedIdealIndex f c hc, ∀ x : ℍ, B i < ((P i)⁻¹ • x).im →
    (klein x ∈ affineRegion f ↔ mixedIdealLeft f c hc i (P i) ≤ ((P i)⁻¹ • x).re ∧
      ((P i)⁻¹ • x).re ≤ mixedIdealRight f c hc i (P i)))
variable (A : Set ℍ)
variable (hcut : A = mixedRealPolygon f \ ⋃ i : MixedIdealIndex f c hc,
  {x : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • x).im})

abbrev MixedBoundaryPiece : Type := RefinedWord (affineVertices f).card
  (fun i => ‖orderedAffineVertex f c hc i‖ = 1)

def mixedBoundaryNext : Equiv.Perm (MixedBoundaryPiece f c hc) := refinedPermutation _

def mixedBoundaryArc (a : MixedBoundaryPiece f c hc) : unitInterval → ℍ :=
  match a with
  | .inl j => mixedRetainedSideArc f c hc P q δ hq hδ hsub j
  | .inr i => framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
      (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
      (mixedIdealLeft f c hc i (P i)) (mixedIdealRight f c hc i (P i))

@[simp] theorem mixedBoundaryArc_side (j : Fin (affineVertices f).card) :
    mixedBoundaryArc f c hc P q δ hq hδ hsub (.inl j) =
      mixedRetainedSideArc f c hc P q δ hq hδ hsub j := rfl

@[simp] theorem mixedBoundaryArc_horocycle (i : MixedIdealIndex f c hc) :
    mixedBoundaryArc f c hc P q δ hq hδ hsub (.inr i) =
      framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
        (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
        (mixedIdealLeft f c hc i (P i)) (mixedIdealRight f c hc i (P i)) := rfl

include hcompact in
/-- This is the original true-face intersection argument, with no complete-group model. -/
theorem mixed_distinct_cyclic_side_inter_endpoint
    (i j : Fin (affineVertices f).card) (hij : i ≠ j) (w : ℂ)
    (hi : w ∈ segment ℝ (orderedAffineVertex f c hc i)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)))
    (hj : w ∈ segment ℝ (orderedAffineVertex f c hc j)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card j))) :
    w = orderedAffineVertex f c hc i ∨
      w = orderedAffineVertex f c hc (finRotate (affineVertices f).card i) := by
  classical
  let := Fintype.ofFinite ι
  let p := orderedAffineVertex f c hc
  let next := finRotate (affineVertices f).card
  by_contra hn
  push Not at hn
  have hwopen : w ∈ openSegment ℝ (p i) (p (next i)) :=
    mem_openSegment_of_ne_left_right hn.1.symm hn.2.symm hi
  let e := cyclicTrueFace f hcompact c hc j
  have hface : e.val = segment ℝ (p j) (p (next j)) :=
    cyclicTrueFace_spec f hcompact c hc j
  have hpI := orderedAffineVertex_extreme f c hc i
  have hpN := orderedAffineVertex_extreme f c hc (next i)
  have hpJ := orderedAffineVertex_extreme f c hc j
  have hpJN := orderedAffineVertex_extreme f c hc (next j)
  have hwF : w ∈ e.val := hface.symm ▸ hj
  have hA := (face_isExtreme f e).left_mem_of_mem_openSegment hpI.1 hpN.1 hwF hwopen
  have hC := (face_isExtreme f e).right_mem_of_mem_openSegment hpI.1 hpN.1 hwF hwopen
  rw [hface] at hA hC
  have hAe := (mem_extremePoints_iff_forall_segment.mp hpI).2 _ hpJ.1 _ hpJN.1 hA
  have hCe := (mem_extremePoints_iff_forall_segment.mp hpN).2 _ hpJ.1 _ hpJN.1 hC
  have hab : p i ≠ p (next i) := orderedAffineVertex_adjacent_ne f hcompact c hc i
  have he : segment ℝ (p i) (p (next i)) = segment ℝ (p j) (p (next j)) := by
    dsimp only [p]
    rcases hAe with hA | hA <;> rcases hCe with hC | hC
    · exact (hab (hA.symm.trans hC)).elim
    · rw [hA, hC]
    · rw [hA, hC, segment_symm]
    · exact (hab (hA.symm.trans hC)).elim
  exact hij (cyclicTrueFace_injective f hcompact c hc
    (Subtype.ext ((cyclicTrueFace_spec f hcompact c hc i).trans
      (he.trans (cyclicTrueFace_spec f hcompact c hc j).symm))))

include hcompact in
theorem mixed_open_cyclic_side_avoids_other_side
    (i j : Fin (affineVertices f).card) (hij : i ≠ j) (w : ℂ)
    (hi : w ∈ openSegment ℝ (orderedAffineVertex f c hc i)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card i)))
    (hj : w ∈ segment ℝ (orderedAffineVertex f c hc j)
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card j))) : False := by
  have he := mixed_distinct_cyclic_side_inter_endpoint f c hc hcompact i j hij w
    (openSegment_subset_segment _ _ _ hi) hj
  rcases he with he | he
  · rw [he] at hi
    exact orderedAffineVertex_adjacent_ne f hcompact c hc i (left_mem_openSegment_iff.mp hi)
  · rw [he] at hi
    exact orderedAffineVertex_adjacent_ne f hcompact c hc i (right_mem_openSegment_iff.mp hi)

include hdisj in
theorem mixed_pairwise_disjoint_cut_arcs :
    Pairwise (fun i k : MixedIdealIndex f c hc => Disjoint
      (range (framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
        (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
        (mixedIdealLeft f c hc i (P i)) (mixedIdealRight f c hc i (P i))))
      (range (framedHorocycleArc (P k) (actualHorocycleHeight (q k) δ)
        (actualHorocycleHeight_pos (q k) δ (hq k) hδ)
        (mixedIdealLeft f c hc k (P k)) (mixedIdealRight f c hc k (P k))))) := by
  intro i k hik
  apply disjoint_left.mpr
  intro x hxi hxk
  exact disjoint_left.mp (hdisj hik)
    (framedHorocycleArc_klein_subset_cap _ _ _ _ _ ⟨x, hxi, rfl⟩)
    (framedHorocycleArc_klein_subset_cap _ _ _ _ _ ⟨x, hxk, rfl⟩)

include hcompact hsub hpole hhigh hBstrip in
theorem mixed_cut_arc_meets_side_only_endpoints (i : MixedIdealIndex f c hc)
    (j : Fin (affineVertices f).card) (t : I)
    (hx : framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
      (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
      (mixedIdealLeft f c hc i (P i)) (mixedIdealRight f c hc i (P i)) t ∈
        mixedRetainedSide f c hc A j) : t = 0 ∨ t = 1 := by
  by_cases ht0 : t = 0
  · exact Or.inl ht0
  by_cases ht1 : t = 1
  · exact Or.inr ht1
  have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun he => ht0 (Subtype.ext he.symm))
  have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun he => ht1 (Subtype.ext he))
  have hi := framed_cut_arc_interior (mixedRealPolygon f) (P i) (actualHorocycleHeight (q i) δ)
    (actualHorocycleHeight_pos (q i) δ (hq i) hδ) _ _
    (exists_mixed_ideal_corner_high_strip f hcompact c hc hsub i (P i) (hpole i)).1
    (B i) (hhigh i) (hBstrip i) t h0 h1
  have hfront : framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
      (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
      (mixedIdealLeft f c hc i (P i)) (mixedIdealRight f c hc i (P i)) t ∈
      frontier (mixedRealPolygon f) := by
    rw [frontier_mixedRealPolygon f hcompact c hc]
    exact mem_iUnion.mpr ⟨j, hx.1⟩
  exact (disjoint_left.mp disjoint_interior_frontier hi hfront).elim

include hcompact hsub hpole hstrip havoid hdisj in
/-- Meeting an ORIGINAL finite start forces the true retained arc parameter to zero. -/
theorem mixed_retainedArc_original_start_parameter (j : Fin (affineVertices f).card)
    (t : I) (he : klein (mixedRetainedSideArc f c hc P q δ hq hδ hsub j t) =
      orderedAffineVertex f c hc j) :
    t = 0 ∧ ‖orderedAffineVertex f c hc j‖ < 1 := by
  have hk : ‖orderedAffineVertex f c hc j‖ < 1 := he ▸ klein_norm_lt_one _
  refine ⟨?_, hk⟩
  apply injective_mixedRetainedSideArc f c hc P q δ hq hδ hcompact hsub hpole hstrip havoid hdisj j
  apply klein_injective
  erw [mixedRetainedSideArc_zero, klein_mixedRetainedSideStartPoint]
  simpa only [mixedRetainedSideStart, dite_eq_right hk.ne] using he

include hcompact hsub hpole hstrip havoid hdisj in
/-- The analogous statement at the original finish includes the closing side. -/
theorem mixed_retainedArc_original_finish_parameter (j : Fin (affineVertices f).card)
    (t : I) (he : klein (mixedRetainedSideArc f c hc P q δ hq hδ hsub j t) =
      orderedAffineVertex f c hc (finRotate (affineVertices f).card j)) :
    t = 1 ∧ ‖orderedAffineVertex f c hc
      (finRotate (affineVertices f).card j)‖ < 1 := by
  have hk : ‖orderedAffineVertex f c hc
      (finRotate (affineVertices f).card j)‖ < 1 := he ▸ klein_norm_lt_one _
  refine ⟨?_, hk⟩
  apply injective_mixedRetainedSideArc f c hc P q δ hq hδ hcompact hsub hpole hstrip havoid hdisj j
  apply klein_injective
  erw [mixedRetainedSideArc_one, klein_mixedRetainedSideFinishPoint]
  simpa only [mixedRetainedSideFinish, dite_eq_right hk.ne] using he

include hcompact hsub hpole hstrip havoid hdisj hcut in
/-- Exact fibers for two genuine retained geodesic arcs. -/
theorem mixedBoundaryArc_side_side_fiber (i j : Fin (affineVertices f).card)
    (u v : I) (he : mixedRetainedSideArc f c hc P q δ hq hδ hsub i u =
      mixedRetainedSideArc f c hc P q δ hq hδ hsub j v) :
    CyclicFiber (mixedBoundaryNext f c hc) (.inl i, u) (.inl j, v) := by
  classical
  by_cases hij : i = j
  · subst j
    exact Or.inl (Prod.ext rfl
      (injective_mixedRetainedSideArc f c hc P q δ hq hδ hcompact hsub hpole hstrip havoid hdisj
          i he))
  have hi : mixedRetainedSideArc f c hc P q δ hq hδ hsub i u ∈
      mixedRetainedSide f c hc A i := by
    rw [← range_mixedRetainedSideArc f c hc P q δ hq hδ hcompact hsub hpole hstrip havoid hdisj
        A hcut]
    exact ⟨u, rfl⟩
  have hj : mixedRetainedSideArc f c hc P q δ hq hδ hsub i u ∈
      mixedRetainedSide f c hc A j := by
    rw [he, ← range_mixedRetainedSideArc f c hc P q δ hq hδ hcompact hsub hpole hstrip havoid
        hdisj A hcut]
    exact ⟨v, rfl⟩
  have hI := mixed_distinct_cyclic_side_inter_endpoint f c hc hcompact i j hij _ hi.1 hj.1
  have hJ := mixed_distinct_cyclic_side_inter_endpoint f c hc hcompact j i (Ne.symm hij) _ hj.1 hi.1
  rcases hI with hI | hI <;> rcases hJ with hJ | hJ
  · exact (hij (orderedAffineVertex_injective f c hc (hI.symm.trans hJ))).elim
  · have hidx := orderedAffineVertex_injective f c hc (hI.symm.trans hJ)
    have hu := mixed_retainedArc_original_start_parameter f c hc P q δ hq hδ hcompact hsub
      hpole hstrip havoid hdisj i u hI
    have hv := mixed_retainedArc_original_finish_parameter f c hc P q δ hq hδ hcompact hsub
      hpole hstrip havoid hdisj j v (he ▸ hJ)
    refine Or.inr (Or.inr ⟨hu.1, hv.1, ?_⟩)
    simp only [mixedBoundaryNext, refinedPermutation_inl, ← hidx, dite_eq_right hu.2.ne]
  · have hidx := orderedAffineVertex_injective f c hc (hI.symm.trans hJ)
    have hu := mixed_retainedArc_original_finish_parameter f c hc P q δ hq hδ hcompact hsub
      hpole hstrip havoid hdisj i u hI
    have hv := mixed_retainedArc_original_start_parameter f c hc P q δ hq hδ hcompact hsub
      hpole hstrip havoid hdisj j v (he ▸ hJ)
    refine Or.inr (Or.inl ⟨hu.1, hv.1, ?_⟩)
    simp only [mixedBoundaryNext, refinedPermutation_inl, hidx, dite_eq_right hv.2.ne]
  · have hidx := orderedAffineVertex_injective f c hc (hI.symm.trans hJ)
    exact (hij ((finRotate (affineVertices f).card).injective hidx)).elim

include hcompact hsub hpole hstrip havoid hdisj hcut hhigh hBstrip in
/-- A retained side and a cut arc share only their genuine consecutive endpoints. -/
theorem mixedBoundaryArc_side_horocycle_fiber (j : Fin (affineVertices f).card)
    (i : MixedIdealIndex f c hc) (u v : I)
    (he : mixedBoundaryArc f c hc P q δ hq hδ hsub (.inl j) u =
      mixedBoundaryArc f c hc P q δ hq hδ hsub (.inr i) v) :
    CyclicFiber (mixedBoundaryNext f c hc) (.inl j, u) (.inr i, v) := by
  classical
  have hz : mixedBoundaryArc f c hc P q δ hq hδ hsub (.inr i) v ∈
      mixedRetainedSide f c hc A j := by
    rw [← he, mixedBoundaryArc_side,
      ← range_mixedRetainedSideArc f c hc P q δ hq hδ hcompact hsub hpole hstrip havoid hdisj A
          hcut]
    exact ⟨u, rfl⟩
  have hv := mixed_cut_arc_meets_side_only_endpoints f c hc P q δ hq hδ hcompact hsub hpole
    B hhigh hBstrip A i j v hz
  obtain ⟨_, _, hL, hR⟩ := mixed_ideal_cut_endpoints f hcompact c hc hsub i (P i) (q i) δ
    (hq i) hδ (hpole i) (hstrip i) (havoid i)
  rcases hv with hv | hv
  · subst v
    have hidx : j = (finRotate (affineVertices f).card).symm i := by
      by_contra hn
      apply mixed_open_cyclic_side_avoids_other_side f c hc hcompact
        ((finRotate (affineVertices f).card).symm i) j (Ne.symm hn) _ _ hz.1
      simpa only [Equiv.apply_symm_apply, mixedBoundaryArc_horocycle,
        framedHorocycleArc_zero] using hR
    subst j
    have hu : u = 1 := by
      apply injective_mixedRetainedSideArc f c hc P q δ hq hδ hcompact hsub hpole hstrip havoid
          hdisj
        ((finRotate (affineVertices f).card).symm i)
      erw [mixedRetainedSideArc_one, mixed_ideal_corner_previous_endpoint]
      exact he
    refine Or.inr (Or.inl ⟨hu, rfl, ?_⟩)
    simp only [mixedBoundaryNext, refinedPermutation_inl, Equiv.apply_symm_apply,
      dite_eq_left i.property]
  · subst v
    have hidx : j = i.val := by
      by_contra hn
      apply mixed_open_cyclic_side_avoids_other_side f c hc hcompact i j (Ne.symm hn) _ _ hz.1
      simpa only [mixedBoundaryArc_horocycle, framedHorocycleArc_one] using hL
    subst j
    have hu : u = 0 := by
      apply injective_mixedRetainedSideArc f c hc P q δ hq hδ hcompact hsub hpole hstrip havoid
          hdisj i
      erw [mixedRetainedSideArc_zero, mixed_ideal_corner_next_endpoint]
      exact he
    exact Or.inr (Or.inr ⟨hu, rfl, rfl⟩)

include hcompact hsub hpole hstrip havoid hdisj hcut hhigh hBstrip in
/-- All fibers of the ACTUAL piece map are proved, without an abstract Jordan input. -/
theorem mixedBoundaryArc_fibers (a b : MixedBoundaryPiece f c hc × I)
    (he : mixedBoundaryArc f c hc P q δ hq hδ hsub a.1 a.2 =
      mixedBoundaryArc f c hc P q δ hq hδ hsub b.1 b.2) :
    CyclicFiber (mixedBoundaryNext f c hc) a b := by
  rcases a with ⟨i, u⟩
  rcases b with ⟨j, v⟩
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      exact mixedBoundaryArc_side_side_fiber f c hc P q δ hq hδ hcompact hsub
        hpole hstrip havoid hdisj A hcut i j u v he
    | inr j =>
      exact mixedBoundaryArc_side_horocycle_fiber f c hc P q δ hq hδ hcompact hsub
        hpole hstrip havoid hdisj B hhigh hBstrip A hcut i j u v he
  | inr i =>
    cases j with
    | inl j =>
      exact CyclicFiber.symm _ (mixedBoundaryArc_side_horocycle_fiber f c hc P q δ hq hδ
          hcompact hsub
        hpole hstrip havoid hdisj B hhigh hBstrip A hcut j i v u he.symm)
    | inr j =>
      by_cases hij : i = j
      · subst j
        have huv : u = v := framedHorocycleArc_injective _ _ _ _ _
          (exists_mixed_ideal_corner_high_strip f hcompact c hc hsub i (P i) (hpole i)).1 he
        exact Or.inl (Prod.ext rfl huv)
      · exact (disjoint_left.mp
          (mixed_pairwise_disjoint_cut_arcs f c hc P q δ hq hδ hdisj hij)
          ⟨u, rfl⟩ ⟨v, he.symm⟩).elim


end WP.Geometry.HyperbolicModel.ConvexDomain
