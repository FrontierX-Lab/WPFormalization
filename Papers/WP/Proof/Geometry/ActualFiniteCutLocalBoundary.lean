import Papers.WP.Proof.Geometry.ActualFiniteCutComponents
import Papers.WP.Proof.Geometry.ActualConvexBoundaryPrimitiveClasses

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric MeasureTheory

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge Axial ConvexDomain
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The actual normalized frame of this actual translated original representative. -/
def liftFrame (c : Classes.Primitive Δ) (γ : Δ) : SL(2, ℝ) :=
  γ * classAxisFrame Δ c

omit [DiscreteTopology Δ] in
lemma axisLift_eq_normalized (c : Classes.Primitive Δ) (γ : Δ) :
    axisLift Δ c γ = range (conjugateAxis (liftFrame Δ c γ)) := by
  rw [axisLift, classAxisFrame_range]
  ext x
  simp only [mem_image, mem_range, exists_exists_eq_and, conjugateAxis, liftFrame,
    mul_smul, Subgroup.smul_def]

/-- Actual local finiteness and disjointness isolate the unique whole cut line at a cut point. -/
theorem cut_line_neighborhood (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (L : Set ℍ) (hL : L ∈ liftLines Δ F) (x : ℍ) (hx : x ∈ L) :
    ∃ r > 0, ball x r ∩ upstairsCut Δ F = ball x r ∩ L := by
  have hclosed (M : liftLines Δ F) : IsClosed (M : Set ℍ) := by
    obtain ⟨c, _, γ, he⟩ := M.property
    rw [he]
    exact axisLift_closed Δ c γ
  have hn := (liftLines_locallyFinite Δ F).iInter_compl_mem_nhds hclosed x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r, hr, ?_⟩
  ext y
  constructor
  · rintro ⟨hyB, hyK⟩
    obtain ⟨M, hM⟩ := mem_iUnion.mp ((upstairsCut_eq_union Δ F).subset hyK)
    obtain ⟨hMF, hyM⟩ := mem_iUnion.mp hM
    by_cases hML : M = L
    · exact ⟨hyB, hML ▸ hyM⟩
    · have hxM : x ∉ M := fun hxM =>
        Set.disjoint_left.mp
          (liftLines_pairwise_disjoint Δ F hs hd hL hMF (fun he => hML he.symm)) hx hxM
      have hnM := mem_iInter₂.mp (hball hyB) (⟨M, hMF⟩ : liftLines Δ F) hxM
      exact (hnM hyM).elim
  · rintro ⟨hyB, hyL⟩
    refine ⟨hyB, ?_⟩
    rw [upstairsCut_eq_union]
    exact mem_iUnion.mpr ⟨L, mem_iUnion.mpr ⟨hL, hyL⟩⟩

/-- The germ is the actual original cut, not a supplied frontier or model boundary. -/
theorem cut_normalized_line_germ (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (x : ℍ) (hx : x ∈ upstairsCut Δ F) :
    ∃ (c : Classes.Primitive Δ) (γ : Δ) (r : ℝ), c ∈ F ∧ 0 < r ∧
      ball x r ∩ upstairsCut Δ F =
        ball x r ∩ range (conjugateAxis (liftFrame Δ c γ)) := by
  obtain ⟨L, hL⟩ := mem_iUnion.mp ((upstairsCut_eq_union Δ F).subset hx)
  obtain ⟨hLF, hxL⟩ := mem_iUnion.mp hL
  obtain ⟨r, hr, he⟩ := cut_line_neighborhood Δ F hs hd L hLF x hxL
  obtain ⟨c, hc, γ, rfl⟩ := hLF
  exact ⟨c, γ, r, hc, hr, (he.trans (by rw [axisLift_eq_normalized]))⟩

/-- This is only a subset germ for the constructed frontier, not an unproved half-plane chart. -/
theorem pieceDomain_frontier_local_subset_line (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) (x : ℍ) (hx : x ∈ frontier (pieceDomain Δ F z)) :
    ∃ (c : Classes.Primitive Δ) (γ : Δ) (r : ℝ), c ∈ F ∧ 0 < r ∧
      ball x r ∩ frontier (pieceDomain Δ F z) ⊆
        ball x r ∩ range (conjugateAxis (liftFrame Δ c γ)) := by
  obtain ⟨c, γ, r, hc, hr, he⟩ := cut_normalized_line_germ Δ F hs hd x
    (pieceDomain_frontier_subset_cut Δ F z hz hx)
  refine ⟨c, γ, r, hc, hr, ?_⟩
  rw [← he]
  exact inter_subset_inter_right _ (pieceDomain_frontier_subset_cut Δ F z hz)

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
lemma upstairsCut_eq_orbit_union (F : Finset (Classes.Primitive Δ)) :
    upstairsCut Δ F = ⋃ c : F, ⋃ γ : Δ, axisLift Δ c.val γ := by
  ext x
  rw [upstairsCut_eq_union]
  constructor
  · intro hx
    obtain ⟨L, hL⟩ := mem_iUnion.mp hx
    obtain ⟨hLF, hxL⟩ := mem_iUnion.mp hL
    obtain ⟨c, hc, γ, rfl⟩ := hLF
    exact mem_iUnion.mpr ⟨⟨c, hc⟩, mem_iUnion.mpr ⟨γ, hxL⟩⟩
  · intro hx
    obtain ⟨c, hc⟩ := mem_iUnion.mp hx
    obtain ⟨γ, hxL⟩ := mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨axisLift Δ c.val γ,
      mem_iUnion.mpr ⟨⟨c.val, c.property, γ, rfl⟩, hxL⟩⟩

/-- The original full cut has null Poincare area; no area-finiteness input is needed. -/
theorem upstairsCut_volume_zero (F : Finset (Classes.Primitive Δ)) :
    volume (upstairsCut Δ F) = 0 := by
  rw [upstairsCut_eq_orbit_union]
  apply measure_iUnion_null
  intro c
  apply measure_iUnion_null
  intro γ
  rw [axisLift_eq_normalized]
  exact volume_conjugateAxis (liftFrame Δ c.val γ)

/-- The real closure domain's true frontier has null area before side-adjacency is finished. -/
theorem pieceDomain_frontier_volume_zero (F : Finset (Classes.Primitive Δ))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) : volume (frontier (pieceDomain Δ F z)) = 0 :=
  measure_mono_null (pieceDomain_frontier_subset_cut Δ F z hz) (upstairsCut_volume_zero Δ F)

/-- The same actual quotient's physical boundary is null for its actual canonical area. -/
theorem pieceDomain_boundary_area_zero (F : Finset (Classes.Primitive Δ))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    canonicalArea (pieceGroup Δ F z) (pieceDomain Δ F z)
      (boundary (pieceGroup Δ F z) (pieceDomain Δ F z)) = 0 := by
  let Γ := pieceGroup Δ F z
  let C := pieceDomain Δ F z
  have hi : Invariant Γ C := pieceDomain_invariant Δ F z
  have hc : IsClosed C := pieceDomain_closed Δ F z
  have ha : OrbitSurface.area Γ (frontier (imageDomain Γ C)) = 0 := by
    rw [OrbitSurface.area_apply Γ isClosed_frontier.measurableSet, preimage_frontier Γ C hi]
    exact measure_mono_null inter_subset_left (pieceDomain_frontier_volume_zero Δ F z hz)
  rw [canonicalArea_apply Γ C hi hc]
  exact measure_mono_null (image_preimage_subset Subtype.val _) ha

end WP.Geometry.HyperbolicModel.FiniteCut
