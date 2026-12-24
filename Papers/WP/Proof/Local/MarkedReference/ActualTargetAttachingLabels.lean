import Papers.WP.Proof.Local.MarkedReference.ActualTargetClosedEnds
import Papers.WP.Proof.Geometry.ActualFiniteCutNeckPush

/-! The actual labelled compact-core circles are exactly the attaching
circles of the corresponding full target cylinders. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicCusps
open PrimitiveAxisBridge FiniteCut PhysicalCuspLabels

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "K" => finiteCutCompactCore Δ F z hz
local notation "M" => markedCoreBoundary Δ F hs hd z hz hf
local notation "H" => actualTargetCompactHomeomorph Δ F z hz
local notation "A" => markedBoundaryPrimitiveAxis Δ F hs hd z hz
local notation "π" => OrbitSurface.projection D
local notation "Fend" => actualTargetClosedEndSets Δ F hs hd z hz
local notation "E" => markedCircleHomeomorph Δ F hs hd z hz hf
local notation "L" => markedBoundaryComponents Δ F hs hd z hz hf
local notation "e" => finiteCutCoreDepth Δ F z hz
local notation "W" => markedTargetFunnelWall Δ F hs hd z hz
local notation "hZ" => component_subset_interior_domain Δ F z (mem_cutComponent Δ F z hz)

private theorem markedCircle_in_its_closed_end
    (j : markedIndex Δ F z) (t : AddCircle (markedPeriod Δ F hs hd z hz j)) :
    ((H) ((E) ⟨j,t⟩).val).val ∈ Fend j := by
  cases j with
  | inl i =>
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective t
    have hProj : ((H) ((E) ⟨.inl i,(r : AddCircle (physicalPeriod Δ F hs hd z hz i))⟩).val).val =
        π ((A i).axis r) := physicalCircle_parameter Δ F hs hd z hz i r
    exact ⟨(A i).axis r,(closure_wallOutside C z hZ (W i)).symm ▸ Or.inr (mem_range_self r),hProj.symm⟩
  | inr c =>
    change (coreNeck Δ F hs hd z hz hf c t).val.val ∈ closure (cuspClassRegionAt D e c)
    exact frontier_subset_closure (coreNeck_frontier Δ F hs hd z hz hf c t)

private theorem closed_end_core_point_on_markedCircle
    (j : markedIndex Δ F z) (p : K) (hp : ((H) p).val ∈ Fend j) :
    ∃ t : AddCircle (markedPeriod Δ F hs hd z hz j), ((E) ⟨j,t⟩).val = p := by
  cases j with
  | inl i =>
    obtain ⟨x,hx,hxp⟩ := hp
    have hxC : x ∈ C := by
      rw [← preimage_imageDomain D C (pieceDomain_invariant Δ F z)]
      rw [mem_preimage,hxp]
      exact p.val.property
    have hxW : x ∈ (W i).val := by
      have ht := (closure_wallOutside C z hZ (W i)).subset hx
      exact ht.resolve_left (fun h =>
        disjoint_left.mp (wallOutside_disjoint_domain C (pieceDomain_geodesicallyConvex Δ F z)
          z hZ (W i)) h hxC)
    obtain ⟨r,hr⟩ := hxW
    refine ⟨(r : AddCircle (physicalPeriod Δ F hs hd z hz i)),Subtype.ext (Subtype.ext ?_)⟩
    change (physicalCircle Δ F hs hd z hz i
      (r : AddCircle (physicalPeriod Δ F hs hd z hz i))).val.val.val = p.val.val
    exact (physicalCircle_parameter Δ F hs hd z hz i r).trans
      ((congrArg π hr).trans hxp)
  | inr c =>
    have hC := ((H) p).property.2
    change p.val.val ∉ parabolicThinPart D e at hC
    have hNot : p.val.val ∉ cuspClassRegionAt D e c := fun h =>
      hC ((parabolicThinPart_eq_cuspClassRegions D e).superset (mem_iUnion.mpr ⟨c,h⟩))
    have hFront : p.val.val ∈ frontier (cuspClassRegionAt D e c) := by
      rw [frontier,(isOpen_cuspClassRegionAt D e c).interior_eq]
      exact ⟨hp,hNot⟩
    rw [cuspClassRegionAt_representative,
      frontier_cuspRegion D (cuspClassPrimitive D c).val (cuspClassPrimitive D c).property
        (cuspClassFrame D c) (cuspClassShift D c) (cuspClassFrame_form D c)
        (cuspClassShift_ne_zero D c) e (finiteCutCoreDepth_pos Δ F z hz)
        (finiteCutCoreDepth_lt_quarter Δ F z hz)] at hFront
    obtain ⟨t,ht⟩ := hFront
    exact ⟨t,Subtype.ext (Subtype.ext ht)⟩

/-- The exact end carrier and the exact label on the compact cut select
the same attaching circle, including all original cusp and physical cases. -/
theorem actualTargetClosedEnd_attach_label
    (j : markedIndex Δ F z) (p : K) :
    ((H) p).val ∈ Fend j ↔
      ∃ hb : p ∈ M, (L) (ConnectedComponents.mk (⟨p,hb⟩ : M)) = j := by
  constructor
  · intro hp
    obtain ⟨t,rfl⟩ := closed_end_core_point_on_markedCircle Δ F hs hd z hz hf j p hp
    exact ⟨((E) ⟨j,t⟩).property,markedBoundaryComponents_mk Δ F hs hd z hz hf j t⟩
  · rintro ⟨hb,hj⟩
    obtain ⟨⟨i,t⟩,hi⟩ := (E).surjective ⟨p,hb⟩
    have he := markedBoundaryComponents_mk Δ F hs hd z hz hf i t
    rw [hi,hj] at he
    subst i
    have hep : ((E) ⟨j,t⟩).val = p := congrArg Subtype.val hi
    exact hep ▸ markedCircle_in_its_closed_end Δ F hs hd z hz hf j t

end WP.V5.Local.MarkedReference
