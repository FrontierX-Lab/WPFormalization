import Papers.WP.Proof.Topology.CompactCuspBoundaryLimits

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels
open PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCusps.DepthTransport
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open WP.Geometry.HyperbolicMargulis Axial.AxisClassification

/-- The shared literal closed free-arc union, with no classification hidden in its definition. -/
def freeArcImage {X ι κ : Type} (physical : ι → Prop) (Q0 : ι ⊕ κ → unitInterval → X) : Set X :=
  (⋃ i, ⋃ (_h : physical i), range (Q0 (.inl i))) ∪ ⋃ j, range (Q0 (.inr j))

theorem freeArcImage_whole {X ι κ : Type} (physical : ι → Prop)
    (Q0 : ι ⊕ κ → unitInterval → X) :
    freeArcImage physical Q0 =
      (⋃ i, ⋃ (_h : physical i), range (Q0 (.inl i))) ∪ ⋃ j, range (Q0 (.inr j)) := rfl

/-- A genuine primitive level belongs to its original cusp-class frontier. -/
theorem primitive_level_in_class_frontier (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (δ : ℝ) (hδ : 0 < δ) (hs : δ < 1 / 4) (x : ℍ)
    (hx : (P⁻¹ • x).im = actualHorocycleHeight q δ) :
    OrbitSurface.projection Γ x ∈
      ⋃ c : ParabolicCuspClass Γ, frontier (cuspClassRegionAt Γ δ c) := by
  have hp : OrbitSurface.projection Γ x ∈ frontier (cuspRegion Γ δ γ) := by
    rw [frontier_cuspRegion Γ γ hγ P q hform hq δ hδ hs,
      range_actualHorocycle Γ γ P q hform hq δ hδ]
    exact ⟨x, (actualHorocycleHeight_displacement P γ q δ hform hq hδ x).mpr hx, rfl⟩
  exact mem_iUnion.mpr ⟨Quotient.mk (parabolicCuspSetoid Γ) ⟨γ, hγ⟩, hp⟩

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "T" => relativePhysicalSupportLines Δ F z hz hf hs hd
local notation "o" => finiteCutInteriorCoreCenter Δ F z hz hf
local notation "D" => relativeFiniteCutDomain Δ F z hz hf
local notation "e" => finiteCutCoreDepth Δ F z hz

variable {ι : Type}
variable (γ : ι → pieceGroup Δ F z) (P : ι → SL(2, ℝ)) (q : ι → ℝ)
variable (hprim : ∀ i : ι, γ i ∈ primitiveParabolics (pieceGroup Δ F z)) (hq : ∀ i : ι, q i ≠ 0)
variable (hform : ∀ i : ι, inFrame (P i) (γ i) = unipotent (q i) ∨
  inFrame (P i) (γ i) = -unipotent (q i))
variable (δ : ℝ) (hδ : 0 < δ) (hδe : δ ≤ finiteCutCoreDepth Δ F z hz) (hδsmall : δ < 1 / 4)
variable (hcut : relativeFiniteCutDomain Δ F z hz hf ∩
  OrbitSurface.projection (pieceGroup Δ F z) ⁻¹'
    deepParabolicTruncation (pieceGroup Δ F z) δ =
  relativeFiniteCutDomain Δ F z hz hf \ ⋃ i : ι,
    {x : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • x).im})

include hcut hδe hs hd in
/-- Every open cusp point outside the deeper closed thin part has an actual compact-buffer lift. -/
theorem buffered_open_cusp_lifts (a : ℝ) (c : ParabolicCuspClass Γ) (y : OrbitSurface Γ)
    (hy : y ∈ cuspClassRegionAt Γ δ c \ closure (parabolicThinPart Γ a)) :
    y ∈ ⋃ i : ι, OrbitSurface.projection Γ ''
      (relativeFiniteCutTruncatedDomain Δ F z hz hf a ∩
        {x : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • x).im}) := by
  have hyC : y ∈ imageDomain Γ C := by
    have hyouter := classRegion_mono Γ δ (finiteCutDepthSupport Δ F z hz)
      (hδe.trans (finiteCutDepthSupport_bounds Δ F z hz).2.1.le) c hy.1
    exact (image_mono subset_closure)
      (finiteCut_depth_support_inside Δ F z hz c (subset_closure hyouter))
  let yQ : Space Γ C := ⟨y, hyC⟩
  let yK : finiteCutDepthCore Δ F z hz hf hs hd a :=
    ⟨yQ, fun h => hy.2 (subset_closure h)⟩
  obtain ⟨x, hx⟩ := relativeTruncatedCoreProjection_surjective Δ F z hz hf hs hd a yK
  have hxy : OrbitSurface.projection Γ x.val = y :=
    congrArg (fun u => u.val.val) hx
  have hythin : y ∈ parabolicThinPart Γ δ := by
    rw [parabolicThinPart_eq_cuspClassRegions]
    exact mem_iUnion.mpr ⟨c, hy.1⟩
  have hsmall : x.val ∈ ⋃ i : ι,
      {x : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • x).im} := by
    by_contra hn
    have hxdeep : x.val ∈ D ∩
        OrbitSurface.projection Γ ⁻¹' deepParabolicTruncation Γ δ :=
      (Set.ext_iff.mp hcut x.val).mpr ⟨x.property.1, hn⟩
    exact hxdeep.2 (hxy.symm ▸ hythin)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hsmall
  exact mem_iUnion.mpr ⟨i, x.val, ⟨x.property, hi⟩, hxy⟩

include γ hprim hq hform hδ hδe hδsmall hcut hs hd in
/-- The complete union of canonical cusp frontiers equals the actual ideal-level images.
The compact deeper buffer proves the reverse inclusion at every endpoint. -/
theorem projected_ideal_levels_eq_canonical_frontiers [Finite ι] :
    (⋃ i : ι, OrbitSurface.projection Γ ''
      (D ∩ {x : ℍ | ((P i)⁻¹ • x).im = actualHorocycleHeight (q i) δ})) =
      ⋃ c : ParabolicCuspClass Γ, frontier (cuspClassRegionAt Γ δ c) := by
  classical
  let := finite_finiteCutCuspClasses Δ F z hz hf
  apply subset_antisymm
  · intro p hp
    obtain ⟨i, x, ⟨_hxD, hxheight⟩, rfl⟩ := mem_iUnion.mp hp
    exact primitive_level_in_class_frontier Γ (γ i) (hprim i) (P i) (q i) (hq i)
      (hform i) δ hδ hδsmall x hxheight
  · intro p hp
    obtain ⟨c, hpc⟩ := mem_iUnion.mp hp
    let a := δ / 2
    have ha : 0 < a := by dsimp [a]; positivity
    have haδ : a < δ := by dsimp [a]; linarith
    have hae : a ≤ e := haδ.le.trans hδe
    let A := relativeFiniteCutTruncatedDomain Δ F z hz hf a
    let S := cuspClassRegionAt Γ δ c \ closure (parabolicThinPart Γ a)
    have hpS : p ∈ closure S :=
      class_frontier_approached_from_buffer Γ a δ ha haδ hδsmall c p hpc
    have hS : S ⊆ ⋃ i : ι, OrbitSurface.projection Γ ''
        (A ∩ {x : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • x).im}) := by
      intro y hy
      exact buffered_open_cusp_lifts Δ F z hz hf hs hd P q δ hδe hcut a c y hy
    obtain ⟨i, x, hxA, hxlevel, hxp⟩ :=
      WP.Topology.CompactBoundaryLimits.lift_finite_closed_levels A
        (relativeFiniteCutTruncatedDomain_compact Δ F z hz hf hs hd a ha hae)
        (OrbitSurface.projection Γ) (OrbitSurface.continuous_projection Γ)
        (fun i x => ((P i)⁻¹ • x).im)
        (fun i => UpperHalfPlane.continuous_im.comp (continuous_const_smul (P i)⁻¹))
        (fun i => actualHorocycleHeight (q i) δ) S hS p hpS
    have hpdeep : p ∈ deepParabolicTruncation Γ δ := by
      change p ∉ parabolicThinPart Γ δ
      rw [parabolicThinPart_eq_cuspClassRegions]
      intro hh
      obtain ⟨d, hd⟩ := mem_iUnion.mp hh
      by_cases hdc : d = c
      · subst d
        exact hpc.2 (by rw [(isOpen_cuspClassRegionAt Γ δ c).interior_eq]; exact hd)
      · exact disjoint_left.mp (cuspClassClosedTails_pairwiseDisjoint Γ δ hδ hδsmall
          (Ne.symm hdc)) (frontier_subset_closure hpc) (subset_closure hd)
    have hxnot : ¬actualHorocycleHeight (q i) δ < ((P i)⁻¹ • x).im := by
      intro hh
      have hxsmall := (mem_displacementRegion_iff_actual_height (P i) (γ i) (q i) δ hδ
        (hform i) x).mpr hh
      apply hpdeep
      exact ⟨x, hxp, γ i, (hprim i).1, (hprim i).2.1, hxsmall⟩
    exact mem_iUnion.mpr ⟨i, x, ⟨hxA.1, le_antisymm (le_of_not_gt hxnot) hxlevel⟩, hxp⟩

include hs hd hδ hδe in
/-- Transported closed physical arcs have exactly the original physical point set in Ke. -/
theorem physical_arc_ranges (physical : ι → Prop) (side : ι → Set ℍ)
    (arc : ι → unitInterval → ℍ)
    (hm : ∀ i t, arc i t ∈ relativeFiniteCutTruncatedDomain Δ F z hz hf δ)
    (hrange : ∀ i, range (arc i) = side i ∩ relativeFiniteCutTruncatedDomain Δ F z hz hf δ)
    (hside : ∀ i, physical i → side i ⊆ frontier C ∩ D)
    (hcover : ∀ p : Space Γ C, p ∈ boundary Γ C ↔
      ∃ i, physical i ∧ ∃ x ∈ side i, OrbitSurface.projection Γ x = p.val) :
    (⋃ i, ⋃ (_hi : physical i), range (fun t =>
      relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe ⟨arc i t, hm i t⟩)) =
        {p : finiteCutCompactCore Δ F z hz | p.val ∈ boundary Γ C} := by
  apply subset_antisymm
  · intro p hp
    obtain ⟨i, hpi⟩ := mem_iUnion.mp hp
    obtain ⟨hi, t, rfl⟩ := mem_iUnion.mp hpi
    have hxside := (hrange i).subset (mem_range_self t)
    have hxF := (hside i hi hxside.1).1
    have hpval := relativeTruncatedToOriginalCore_physical Δ F z hz hf hs hd δ hδ hδe
      ⟨arc i t, hm i t⟩ hxF
    change (relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe
      ⟨arc i t, hm i t⟩).val.val ∈ frontier (imageDomain Γ C)
    rw [hpval]
    change arc i t ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C)
    rw [preimage_frontier Γ C (pieceDomain_invariant Δ F z)]
    exact hxF
  · intro p hp
    obtain ⟨i, hi, x, hxside, hxp⟩ := (hcover p.val).mp hp
    have hxD := (hside i hi hxside).2
    have hxA : x ∈ relativeFiniteCutTruncatedDomain Δ F z hz hf δ := by
      refine ⟨hxD, ?_⟩
      change OrbitSurface.projection Γ x ∈ deepParabolicTruncation Γ δ
      rw [hxp]
      exact finiteCut_physical_mem_depthCore Δ F z hz hf hs hd δ hδe p.val hp
    obtain ⟨t, ht⟩ := (hrange i).symm.subset ⟨hxside, hxA⟩
    apply mem_iUnion.mpr
    refine ⟨i, mem_iUnion.mpr ⟨hi, t, ?_⟩⟩
    apply Subtype.ext
    apply Subtype.ext
    exact (relativeTruncatedToOriginalCore_physical Δ F z hz hf hs hd δ hδ hδe
      ⟨arc i t, hm i t⟩ (ht.symm ▸ (hside i hi hxside).1)).trans
        ((congrArg (OrbitSurface.projection Γ) ht).trans hxp)

include hs hd hδ hδe hδsmall in
/-- Whole canonical e-neck ranges, with every original signed circular parameter retained. -/
theorem ideal_arc_ranges (side : ι → Set ℍ) (arc : ι → unitInterval → ℍ)
    (hm : ∀ i t, arc i t ∈ relativeFiniteCutTruncatedDomain Δ F z hz hf δ)
    (hrange : ∀ i, range (arc i) = side i)
    (hlevels : (⋃ i, OrbitSurface.projection Γ '' side i) =
      ⋃ c : ParabolicCuspClass Γ, frontier (cuspClassRegionAt Γ δ c)) :
    (⋃ i, range (fun t => relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe
      ⟨arc i t, hm i t⟩)) =
      {p : finiteCutCompactCore Δ F z hz | ∃ c : ParabolicCuspClass Γ,
        ∃ u : AddCircle (cuspClassShift Γ c), p.val =
          finiteCutDepthHorocycle Δ F z hz hf hs hd e
            (finiteCutCoreDepth_pos Δ F z hz) le_rfl c u} := by
  apply subset_antisymm
  · intro p hp
    obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hp
    have hpF : OrbitSurface.projection Γ (arc i t) ∈
        ⋃ c : ParabolicCuspClass Γ, frontier (cuspClassRegionAt Γ δ c) :=
      hlevels.subset (mem_iUnion.mpr ⟨i, arc i t, (hrange i).subset (mem_range_self t), rfl⟩)
    obtain ⟨c, hc⟩ := mem_iUnion.mp hpF
    rw [cuspClassRegionAt_representative,
      frontier_cuspRegion Γ (cuspClassPrimitive Γ c).val (cuspClassPrimitive Γ c).property
        (cuspClassFrame Γ c) (cuspClassShift Γ c) (cuspClassFrame_form Γ c)
        (cuspClassShift_ne_zero Γ c) δ hδ hδsmall] at hc
    obtain ⟨u, hu⟩ := hc
    have hπ : (relativeTruncatedCoreProjection Δ F z hz hf hs hd δ
        ⟨arc i t, hm i t⟩).val = finiteCutDepthHorocycle Δ F z hz hf hs hd δ hδ hδe c u :=
      Subtype.ext hu.symm
    exact ⟨c, u, relativeTruncatedToOriginalCore_horocycle Δ F z hz hf hs hd δ hδ hδe
      c u ⟨arc i t, hm i t⟩ hπ⟩
  · intro p hp
    obtain ⟨c, u, hpu⟩ := hp
    have hpF : (finiteCutDepthHorocycle Δ F z hz hf hs hd δ hδ hδe c u).val ∈
        ⋃ d : ParabolicCuspClass Γ, frontier (cuspClassRegionAt Γ δ d) := by
      apply mem_iUnion.mpr
      refine ⟨c, ?_⟩
      rw [cuspClassRegionAt_representative,
        frontier_cuspRegion Γ (cuspClassPrimitive Γ c).val (cuspClassPrimitive Γ c).property
          (cuspClassFrame Γ c) (cuspClassShift Γ c) (cuspClassFrame_form Γ c)
          (cuspClassShift_ne_zero Γ c) δ hδ hδsmall]
      exact ⟨u, rfl⟩
    obtain ⟨i, x, hx, hxπ⟩ := mem_iUnion.mp (hlevels.symm.subset hpF)
    obtain ⟨t, ht⟩ := (hrange i).symm.subset hx
    have hπ : (relativeTruncatedCoreProjection Δ F z hz hf hs hd δ
        ⟨arc i t, hm i t⟩).val = finiteCutDepthHorocycle Δ F z hz hf hs hd δ hδ hδe c u := by
      apply Subtype.ext
      change OrbitSurface.projection Γ (arc i t) = _
      rw [ht]
      exact hxπ
    apply mem_iUnion.mpr
    refine ⟨i, t, Subtype.ext ?_⟩
    exact (relativeTruncatedToOriginalCore_horocycle Δ F z hz hf hs hd δ hδ hδe
      c u ⟨arc i t, hm i t⟩ hπ).trans hpu.symm

end WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels
