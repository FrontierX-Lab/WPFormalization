import Papers.WP.Proof.Geometry.ActualFiniteCutRetainedSides
import Papers.WP.Proof.Geometry.ActualTruncatedBoundaryWord

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Filter _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps

/-- The true upper-half-plane part of the given affine polygon, with no ideal point added. -/
def mixedRealPolygon {ι : Type*} (f : ι → ℂ →ᴬ[ℝ] ℝ) : Set ℍ :=
  klein ⁻¹' affineRegion f

/-- Height closure uses the actual cusp chart, without any orbit finite-area assumption. -/
theorem closure_framed_height_gt (P : SL(2, ℝ)) (Y : ℝ) (hY : 0 < Y) :
    closure {x : ℍ | Y < (P⁻¹ • x).im} = {x : ℍ | Y ≤ (P⁻¹ • x).im} := by
  have hs : {x : ℍ | Y < (P⁻¹ • x).im} =
      (fun x : ℍ => (cuspCoordinates P x).2) ⁻¹' Ioi (Real.log Y) := by
    ext x
    change Y < (P⁻¹ • x).im ↔ Real.log Y < Real.log (P⁻¹ • x).im
    exact (Real.log_lt_log_iff hY (P⁻¹ • x).im_pos).symm
  have hop := isOpenMap_snd.comp (cuspCoordinates P).isOpenMap
  rw [hs]
  change closure ((Prod.snd ∘ cuspCoordinates P) ⁻¹' Ioi (Real.log Y)) = _
  rw [← hop.preimage_closure_eq_closure_preimage
    (continuous_snd.comp (cuspCoordinates P).continuous), closure_Ioi]
  ext x
  exact (Real.log_le_log_iff hY (P⁻¹ • x).im_pos)

variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f)) (c : ℂ) (hc : c ∈ interior (affineRegion f))

include hcompact in
/-- All original genuine cyclic chords, including endpoints, cover the WHOLE frontier. -/
theorem frontier_affineRegion_eq_mixed_chords :
    frontier (affineRegion f) = ⋃ j : Fin (affineVertices f).card,
      segment ℝ (orderedAffineVertex f c hc j)
        (orderedAffineVertex f c hc (finRotate (affineVertices f).card j)) := by
  classical
  let := Fintype.ofFinite ι
  rw [true_faces_frontier_cover f hcompact]
  ext x
  constructor
  · rintro (hx | hx)
    · have hv : x ∈ range (orderedAffineVertex f c hc) := by
        rw [orderedAffineVertex_range, coe_affineVertices]
        exact hx
      obtain ⟨j, rfl⟩ := hv
      exact mem_iUnion.mpr ⟨j, left_mem_segment ℝ _ _⟩
    · obtain ⟨e, he⟩ := mem_iUnion.mp hx
      obtain ⟨j, rfl⟩ := cyclicTrueFace_surjective f hcompact c hc e
      apply mem_iUnion.mpr
      exact ⟨j, (cyclicTrueFace_spec f hcompact c hc j) ▸ faceOpen_subset f hcompact _ he⟩
  · rintro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hh := face_subset_frontier f (cyclicTrueFace f hcompact c hc j)
      ((cyclicTrueFace_spec f hcompact c hc j).symm ▸ hj)
    rw [true_faces_frontier_cover f hcompact] at hh
    exact hh

include hcompact in
/-- Relative frontier in ℍ is transported by the OPEN Klein embedding, not by an
incorrect claim that the closed affine polygon contains only real points. -/
theorem frontier_mixedRealPolygon :
    frontier (mixedRealPolygon f) = ⋃ j : Fin (affineVertices f).card,
      klein ⁻¹' segment ℝ (orderedAffineVertex f c hc j)
        (orderedAffineVertex f c hc (finRotate (affineVertices f).card j)) := by
  have hop : IsOpenMap klein :=
    isOpen_ball.isOpenMap_subtype_val.comp kleinHomeomorph.isOpenMap
  rw [mixedRealPolygon, ← hop.preimage_frontier_eq_frontier_preimage continuous_klein,
    frontier_affineRegion_eq_mixed_chords f hcompact c hc, preimage_iUnion]

variable (P : MixedIdealIndex f c hc → SL(2, ℝ)) (q : MixedIdealIndex f c hc → ℝ)
variable (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ)
variable (hstrip : ∀ i : MixedIdealIndex f c hc, ∀ x : ℍ,
  actualHorocycleHeight (q i) δ ≤ ((P i)⁻¹ • x).im →
    (klein x ∈ affineRegion f ↔ mixedIdealLeft f c hc i (P i) ≤ ((P i)⁻¹ • x).re ∧
      ((P i)⁻¹ • x).re ≤ mixedIdealRight f c hc i (P i)))
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
variable (hpole : ∀ i : MixedIdealIndex f c hc, orderedAffineVertex f c hc i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
variable (hdisj : Pairwise (fun i k : MixedIdealIndex f c hc => Disjoint
  (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
  (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))

include hcompact hsub hpole hstrip in
/-- The level range is the original real polygon intersected with the genuine height level. -/
theorem range_mixed_cut_arc (i : MixedIdealIndex f c hc) :
    range (framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
      (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
      (mixedIdealLeft f c hc i (P i)) (mixedIdealRight f c hc i (P i))) =
      mixedRealPolygon f ∩ {x : ℍ | ((P i)⁻¹ • x).im = actualHorocycleHeight (q i) δ} := by
  rw [range_framedHorocycleArc _ _ _ _ _
    (exists_mixed_ideal_corner_high_strip f hcompact c hc hsub i (P i) (hpole i)).1]
  ext x
  constructor
  · rintro ⟨hx, hxl, hxr⟩
    exact ⟨(hstrip i x hx.ge).mpr ⟨hxl, hxr⟩, hx⟩
  · rintro ⟨hx, he⟩
    exact ⟨he, (hstrip i x he.ge).mp hx⟩

include hcompact hsub hpole hstrip hdisj in
/-- Complete frontier decomposition of the actual all-cap cut. Both directions,
including level points' membership in the cut, are proved from genuine cap separation. -/
theorem frontier_mixed_cut_eq_sides_and_arcs (A : Set ℍ)
    (hcut : A = mixedRealPolygon f \ ⋃ i : MixedIdealIndex f c hc,
      {x : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • x).im}) :
    frontier A = (⋃ j : Fin (affineVertices f).card, mixedRetainedSide f c hc A j) ∪
      ⋃ i : MixedIdealIndex f c hc,
        range (framedHorocycleArc (P i) (actualHorocycleHeight (q i) δ)
          (actualHorocycleHeight_pos (q i) δ (hq i) hδ)
          (mixedIdealLeft f c hc i (P i)) (mixedIdealRight f c hc i (P i))) := by
  classical
  let Y (i : MixedIdealIndex f c hc) := actualHorocycleHeight (q i) δ
  have hm (x : ℍ) : x ∈ A ↔ x ∈ mixedRealPolygon f ∧
      ∀ i : MixedIdealIndex f c hc, ((P i)⁻¹ • x).im ≤ Y i := by
    simp only [hcut, Set.mem_sdiff, mem_iUnion, mem_ofPred_eq, not_exists, not_lt, Y]
  have hSD : A ⊆ mixedRealPolygon f := fun x hx => ((hm x).mp hx).1
  have hclosed : IsClosed A := by
    have he : A = mixedRealPolygon f ∩ ⋂ i : MixedIdealIndex f c hc,
        {x : ℍ | ((P i)⁻¹ • x).im ≤ Y i} := by
      ext x
      simp only [hm, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    rw [he]
    exact ((isClosed_affineRegion f).preimage continuous_klein).inter
      (isClosed_iInter fun i => isClosed_le
        (UpperHalfPlane.continuous_im.comp (continuous_const_smul (P i)⁻¹)) continuous_const)
  have hret (x : ℍ) : x ∈ ⋃ j, mixedRetainedSide f c hc A j ↔
      x ∈ frontier (mixedRealPolygon f) ∧ x ∈ A := by
    rw [frontier_mixedRealPolygon f hcompact c hc]
    simp only [mixedRetainedSide, mem_iUnion, mem_inter_iff, mem_preimage, mem_ofPred_eq,
        exists_and_right]
  ext x
  constructor
  · intro hxF
    have hxA := hclosed.frontier_subset hxF
    by_cases hxDF : x ∈ frontier (mixedRealPolygon f)
    · exact Or.inl ((hret x).mpr ⟨hxDF, hxA⟩)
    have hxDI : x ∈ interior (mixedRealPolygon f) := by
      by_contra hn
      exact hxDF ((mem_frontier_iff_notMem_interior (hSD hxA)).mpr hn)
    by_cases hall : ∀ i : MixedIdealIndex f c hc, ((P i)⁻¹ • x).im < Y i
    · have he (i : MixedIdealIndex f c hc) : ∀ᶠ w : ℍ in 𝓝 x, ((P i)⁻¹ • w).im < Y i :=
        (isOpen_lt (UpperHalfPlane.continuous_im.comp (continuous_const_smul (P i)⁻¹))
          continuous_const).mem_nhds (hall i)
      have hnh : A ∈ 𝓝 x := Filter.mem_of_superset
        (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hxDI) (eventually_all.mpr he))
        (fun w hw => (hm w).mpr ⟨hw.1, fun i => (hw.2 i).le⟩)
      exact ((mem_frontier_iff_notMem_interior hxA).mp hxF
        (mem_interior_iff_mem_nhds.mpr hnh)).elim
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have heq : ((P i)⁻¹ • x).im = Y i := le_antisymm (((hm x).mp hxA).2 i) hi
      right
      apply mem_iUnion.mpr
      refine ⟨i, ?_⟩
      rw [range_mixed_cut_arc f hcompact c hc P q δ hq hδ hstrip hsub hpole]
      exact ⟨hSD hxA, heq⟩
  · rintro (hxR | hxC)
    · obtain ⟨hxD, hxA⟩ := (hret x).mp hxR
      apply (mem_frontier_iff_notMem_interior hxA).mpr
      intro hxI
      exact (mem_frontier_iff_notMem_interior (hSD hxA)).mp hxD (interior_mono hSD hxI)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxC
      rw [range_mixed_cut_arc f hcompact c hc P q δ hq hδ hstrip hsub hpole] at hi
      have hxCap : klein x ∈ actualClosedCuspCap (P i) (Y i) :=
        subset_closure ⟨x, hi.2.ge, rfl⟩
      have hxA : x ∈ A := (hm x).mpr ⟨hi.1, fun j => by
        by_cases hij : i = j
        · simpa only [← hij] using hi.2.le
        · by_contra hn
          exact disjoint_left.mp (hdisj hij) hxCap
            (subset_closure ⟨x, (lt_of_not_ge hn).le, rfl⟩)⟩
      rw [frontier_eq_closure_inter_closure]
      refine ⟨subset_closure hxA, ?_⟩
      have hxcl : x ∈ closure {w : ℍ | Y i < ((P i)⁻¹ • w).im} := by
        rw [closure_framed_height_gt (P i) (Y i) (actualHorocycleHeight_pos _ _ (hq i) hδ)]
        exact hi.2.ge
      exact closure_mono (fun w hw hwA => (not_lt_of_ge (((hm w).mp hwA).2 i)) hw) hxcl


end WP.Geometry.HyperbolicModel.ConvexDomain
