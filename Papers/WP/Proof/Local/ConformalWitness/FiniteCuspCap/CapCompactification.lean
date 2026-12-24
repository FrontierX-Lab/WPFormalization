import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.ActualDepthDisks
import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.ActualCutSideDouble
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Surface
import Papers.WP.Proof.Geometry.ActualFiniteCutDepthPair

/-! Close every parabolic puncture of the actual finite convex side using
its own deeply truncated compact core and its own filled cusp charts. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.FiniteCuspCap

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.CoreCatalogue
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.CuspPuncturedDisk

private theorem truncation_data_of_group_eq
    (L K : Subgroup SL(2, ℝ))
    [DiscreteTopology L] [IsCancelSMul L ℍ] [DiscreteTopology K] [IsCancelSMul K ℍ]
    (h : L = K) (C : Set ℍ) (d : ℝ) :
    (IsCompact (imageDomain L C ∩ deepParabolicTruncation L d) ∧
      Finite (ParabolicCuspClass L) ∧
      ∀ c : ParabolicCuspClass L,
        closure (cuspClassRegionAt L d c) ⊆ interior (imageDomain L C)) ↔
    (IsCompact (imageDomain K C ∩ deepParabolicTruncation K d) ∧
      Finite (ParabolicCuspClass K) ∧
      ∀ c : ParabolicCuspClass K,
        closure (cuspClassRegionAt K d c) ⊆ interior (imageDomain K C)) := by
  cases h
  rfl

section ConvexCap

variable (K : Subgroup SL(2, ℝ)) [DiscreteTopology K] [IsCancelSMul K ℍ]
    (C : Set ℍ) (hi : Invariant K C) (hc : IsClosed C) (hConv : GeodesicallyConvex C)
    (hGeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hB : IsCompact (boundary K C))
    (hfinite : OrbitSurface.area K (imageDomain K C) ≠ ⊤)
include hi hc hConv hGeo o ho hB hfinite

/-- Transfer the compact core of the finite even double back onto the
same subgroup and the same closed domain. Every retained cusp has a
closed tail already inside the original physical boundary. -/
theorem actual_finite_convex_cap_deep_truncation :
    ∃ d : ℝ, 0 < d ∧ d < fillCut ∧
      IsCompact (imageDomain K C ∩ deepParabolicTruncation K d) ∧
      Finite (ParabolicCuspClass K) ∧
      ∀ c : ParabolicCuspClass K,
        closure (cuspClassRegionAt K d c) ⊆ interior (imageDomain K C) := by
  let E := wallEvenSL K C o ho
  let : DiscreteTopology E := wallEvenSL_discrete K C hi hc hConv hGeo o ho
  let : IsCancelSMul E ℍ := wallEvenSL_free K C hi hc hConv hGeo o ho
  let F := seamClasses K C hi hc hConv hGeo o ho hB
  let hO := interior_subset_cutOpen K C hi hc hConv hGeo o ho hB ho
  let hS := seamClasses_simple K C hi hc hConv hGeo o ho hB
  let hD := seamClasses_disjoint K C hi hc hConv hGeo o ho hB
  have hE : OrbitSurface.area E univ ≠ ⊤ := even_finite_area K C hi hc hConv hGeo o ho hfinite
  let d := min (finiteCutCoreDepth E F o hO) (fillCut / 2)
  have hd : 0 < d := lt_min (finiteCutCoreDepth_pos E F o hO) (half_pos fillCut_pos)
  have hdCore : d ≤ finiteCutCoreDepth E F o hO := min_le_left _ _
  have hdFill : d < fillCut := (min_le_right _ _).trans_lt (half_lt_self fillCut_pos)
  have hK : pieceGroup E F o = K := pieceGroup_eq K C hi hc hConv hGeo o ho hB
  have hC : pieceDomain E F o = C := pieceDomain_eq K C hi hc hConv hGeo o ho hB
  have h0 := finiteCutDepthCore_compact E F o hO hE hS hD d hd hdCore
  have hTr : IsCompact (imageDomain (pieceGroup E F o) (pieceDomain E F o) ∩
      deepParabolicTruncation (pieceGroup E F o) d) := by
    have him := h0.image (by fun_prop : Continuous (Subtype.val :
      Space (pieceGroup E F o) (pieceDomain E F o) → OrbitSurface (pieceGroup E F o)))
    convert him using 1
    ext p
    constructor
    · rintro ⟨hp, hTrunc⟩
      exact ⟨⟨p, hp⟩, hTrunc, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.property, hp⟩
  have hFin : Finite (ParabolicCuspClass (pieceGroup E F o)) := finite_finiteCutCuspClasses E F o hO hE
  have hCusp : ∀ c : ParabolicCuspClass (pieceGroup E F o),
      closure (cuspClassRegionAt (pieceGroup E F o) d c) ⊆
        interior (imageDomain (pieceGroup E F o) (pieceDomain E F o)) := by
    intro c
    rw [← componentOrbitImage_eq_domain_interior E F o hO]
    apply (closure_mono ?_).trans (finiteCut_closed_cusp_inside E F o hO c)
    rw [cuspClassRegionAt_representative, cuspClassRegionAt_representative]
    apply image_mono
    intro x hx
    change dist x ((cuspClassPrimitive (pieceGroup E F o) c).val.val • x) < 2 * d at hx
    change dist x ((cuspClassPrimitive (pieceGroup E F o) c).val.val • x) <
      2 * (finiteCutCuspDepth E F o hO / 2)
    linarith [(finiteCutCoreDepth_le_tail E F o hO)]
  refine ⟨d, hd, hdFill, (truncation_data_of_group_eq (pieceGroup E F o) K hK C d).mp ?_⟩
  simpa only [hC] using And.intro hTr (And.intro hFin hCusp)

/-- The intrinsic closed cap together with all its actual filled cusp
centers is compact in the same filled complete subgroup quotient. -/
theorem actual_finite_convex_cap_filling_compact :
    IsCompact (oldPoint K '' imageDomain K C ∪ AddedCenters K) := by
  classical
  obtain ⟨d, hd, hdFill, hCompact, hFin, hTail⟩ :=
    actual_finite_convex_cap_deep_truncation K C hi hc hConv hGeo o ho hB hfinite
  let : Fintype (ParabolicCuspClass K) := Fintype.ofFinite _
  let T := imageDomain K C ∩ deepParabolicTruncation K d
  let F : Finset (ParabolicCuspClass K) := Finset.univ
  have hSame : filledCompletion K T F (cuspDiskRadius d)
      (cuspDiskRadius_strictMono hd hdFill) = oldPoint K '' imageDomain K C ∪ AddedCenters K := by
    rw [filledCompletion_eq_actual_closed_tails K T F d hd hdFill]
    apply Subset.antisymm
    · rintro p (h | h)
      · exact Or.inl (image_mono inter_subset_left h)
      · obtain ⟨c, _, (hC | hC)⟩ := mem_iUnion₂.mp h
        · exact Or.inl (image_mono ((hTail c).trans interior_subset) hC)
        · rw [mem_singleton_iff] at hC
          exact Or.inr ⟨c, hC.symm⟩
    · rintro p (h | ⟨c, rfl⟩)
      · obtain ⟨q, hq, rfl⟩ := h
        by_cases hqd : q ∈ deepParabolicTruncation K d
        · exact Or.inl ⟨q, ⟨hq, hqd⟩, rfl⟩
        · right
          have hqThin : q ∈ parabolicThinPart K d := by simpa [deepParabolicTruncation] using hqd
          rw [parabolicThinPart_eq_cuspClassRegions] at hqThin
          obtain ⟨c, hqc⟩ := mem_iUnion.mp hqThin
          exact mem_iUnion₂.mpr ⟨c, Finset.mem_univ _, Or.inl ⟨q, subset_closure hqc, rfl⟩⟩
      · exact Or.inr (mem_iUnion₂.mpr ⟨c, Finset.mem_univ _, Or.inr rfl⟩)
  rw [← hSame]
  exact filledCompletion_compact K T F _ _ hCompact

end ConvexCap

/-- The physical frontier of the intrinsic cut side is compact, even if
the entire original ambient surface is noncompact and has infinite area. -/
theorem actual_cut_side_boundary_compact
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (F : Finset (Classes.Primitive Γ)) (z : ℍ) (hz : z ∈ cutOpen Γ F)
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d)) :
    IsCompact (boundary (pieceGroup Γ F z) (pieceDomain Γ F z)) := by
  apply (closedPieceAmbientMap_compact_preimage Γ F z hz hs hd (cutTrace Γ F)
    (cutTrace_compact Γ F)).of_isClosed_subset
  · exact isClosed_frontier.preimage continuous_subtype_val
  · rintro ⟨q, hq⟩ hqB
    obtain ⟨y, hy, rfl⟩ := hq
    have hyB : y ∈ frontier (pieceDomain Γ F z) := by
      rw [← preimage_frontier _ _ (pieceDomain_invariant Γ F z)]
      exact hqB
    have hyCut := pieceDomain_frontier_subset_cut Γ F z hz hyB
    change ambientMap Γ F z (OrbitSurface.projection (pieceGroup Γ F z) y) ∈ cutTrace Γ F
    rwa [ambientMap_project]

/-- Filling every actual puncture of the intrinsic side of a finite original
cut yields a compact set in its own filled quotient, with no ambient
finite-area assumption. -/
theorem actual_finite_cut_side_filling_compact
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (F : Finset (Classes.Primitive Γ)) (z : ℍ) (hz : z ∈ cutOpen Γ F)
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (hfinite : OrbitSurface.area Γ
      (connectedComponentIn (cutTrace Γ F)ᶜ (OrbitSurface.projection Γ z)) ≠ ⊤) :
    let K := pieceGroup Γ F z
    let C := pieceDomain Γ F z
    IsCompact (oldPoint K '' imageDomain K C ∪ AddedCenters K) := by
  dsimp only
  refine actual_finite_convex_cap_filling_compact (pieceGroup Γ F z) (pieceDomain Γ F z)
    (pieceDomain_invariant Γ F z) (pieceDomain_closed Γ F z)
    (pieceDomain_geodesicallyConvex Γ F z) (pieceDomain_locallyGeodesicBoundary Γ F hs hd z hz)
    z ((pieceDomain_interior_eq_component Γ F z hz).symm ▸ mem_connectedComponentIn hz)
    (actual_cut_side_boundary_compact Γ F z hz hs hd) ?_
  rwa [actual_cut_closed_component_area_eq Γ F z hz]

end WP.V5.Local.ConformalWitness.FiniteCuspCap
