import Papers.WP.Proof.Geometry.ActualCutDoubleSignedShores
import Papers.WP.Proof.Geometry.ActualDoublePantsReturnSpines

/-! Opposite signed returns of an original cut cuff cannot have
disjoint open interiors in a single actual pair of pants. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial
open WP.V5.Stage1.CoreDoubleSeam

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "hI" => pieceDomain_invariant Δ F z
local notation "hC" => pieceDomain_closed Δ F z
local notation "hK" => pieceDomain_geodesicallyConvex Δ F z
local notation "hG" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
local notation "hZ" => component_subset_interior_domain Δ F z (mem_cutComponent Δ F z hz)
local notation "E" => wallEvenSL Γ C z hZ
local notation "hB" => selected_piece_boundary_isCompact Δ F hs hd z hz
local notation "T" => seamClasses Γ C hI hC hK hG z hZ hB
local notation "πD" => OrbitSurface.projection E
local notation "π" => OrbitSurface.projection Δ

/-- An actual embedded returning interval in one fixed original cut
piece, with the exact old cuff lift at each endpoint. -/
structure ActualSignedCutReturn (c : Classes.Primitive Δ) where
  segment : ℝ → ℍ
  isometry : Isometry segment
  length : ℝ
  length_pos : 0 < length
  simple : InjOn (π ∘ segment) (Icc 0 length)
  firstLift : Δ
  lastLift : Δ
  first_frontier : axisLift Δ c firstLift ⊆ frontier C
  last_frontier : axisLift Δ c lastLift ⊆ frontier C
  first : segment 0 ∈ axisLift Δ c firstLift
  last : segment length ∈ axisLift Δ c lastLift
  open_segment : ∀ t ∈ Ioo 0 length, segment t ∈ cutComponent Δ F z
  same_side : cutLiftSide Δ z c firstLift = cutLiftSide Δ z c lastLift

include hs hd

private theorem original_ambient_projection_eq_of_double_projection_eq
    (x y : ℍ) (hx : x ∈ C) (hy : y ∈ C) (he : πD x = πD y) : π x = π y := by
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
  have hL : Function.Injective (wallLeftMap Γ C z hZ) :=
    (wallOrbitMap_isometry Γ C z hZ hI hC hK hG 1
      (wallGeneratedGroup Γ C z hZ).one_mem).injective
  let a : C := ⟨x,hx⟩
  let b : C := ⟨y,hy⟩
  have he' : restrictedProjection Γ C a = restrictedProjection Γ C b := by
    apply hL
    rw [wallLeftMap_restricted,wallLeftMap_restricted]
    exact he
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ x y).mp (congrArg Subtype.val he')
  exact (OrbitSurface.projection_eq_iff Δ x y).mpr ⟨⟨g,pieceGroup_le Δ F z g.property⟩,hg⟩

/-- On one actual closed piece, equality in the doubled quotient implies
equality in the original ambient quotient at the same physical points. -/
theorem actual_closed_piece_ambient_projection_eq_of_double_eq
    (x y : ℍ) (hx : x ∈ C) (hy : y ∈ C) (he : πD x = πD y) : π x = π y :=
  original_ambient_projection_eq_of_double_projection_eq Δ F hs hd z hz x y hx hy he

set_option maxHeartbeats 850000 in
-- The original double preserves both endpoint lines and intrinsic quotient fibres.
/-- The actual intrinsic double retains the literal arc parametrization,
its length, both physical endpoint geodesics and the projected support. -/
theorem actual_signed_return_readout_in_piece_double_with_axes
    (c : Classes.Primitive Δ) (hc : c ∈ F) (a : ActualSignedCutReturn Δ F z c) :
    letI : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
    letI : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
    ∃ b : DoubledSeamReturn E T C,
      b.segment = a.segment ∧ b.length = a.length ∧
      axisLift Δ c a.firstLift = axisLift E b.cuff b.firstLift ∧
      axisLift Δ c a.lastLift = axisLift E b.cuff b.lastLift ∧
      b.support = (πD '' axisLift Δ c a.firstLift) ∪ (πD ∘ a.segment) '' Ioo 0 a.length := by
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
  obtain ⟨k,hk,p,q,hP,hQ⟩ := actual_common_doubled_seam_of_same_shore Δ F hs hd z hz
    c hc a.firstLift a.lastLift a.first_frontier a.last_frontier a.same_side
  have hInterior (u : ℝ) (hu : u ∈ Ioo 0 a.length) : a.segment u ∈ interior C :=
    component_subset_interior_domain Δ F z (a.open_segment u hu)
  have hClosedArc : a.segment '' Icc 0 a.length ⊆ C := by
    rw [← closure_Ioo a.length_pos.ne]
    exact (image_closure_subset_closure_image a.isometry.continuous).trans
      (closure_minimal (by rintro _ ⟨u,hu,rfl⟩; exact interior_subset (hInterior u hu)) hC)
  have hSimple : InjOn (πD ∘ a.segment) (Icc 0 a.length) := by
    intro s hs' t ht' he
    exact a.simple hs' ht' (original_ambient_projection_eq_of_double_projection_eq Δ F hs hd z hz
      _ _ (hClosedArc (mem_image_of_mem _ hs')) (hClosedArc (mem_image_of_mem _ ht')) he)
  have hDifferent : axisLift Δ c a.firstLift ≠ axisLift Δ c a.lastLift := by
    intro he
    let g := conjugateAxis (liftFrame Δ c a.firstLift)
    have hAxis : axisLift Δ c a.firstLift = range g := axisLift_eq_normalized Δ c a.firstLift
    have hRange := line_range_eq_of_two_points a.segment g a.isometry (isometry_conjugateAxis _)
      (fun h => a.length_pos.ne' (a.isometry.injective h).symm) (mem_range_self (f := a.segment) 0)
      (mem_range_self (f := a.segment) a.length) (hAxis ▸ a.first)
      (hAxis ▸ he.symm ▸ a.last)
    have hp₀ : a.segment (a.length/2) ∈ frontier C :=
      a.first_frontier (hAxis.symm ▸ hRange ▸ mem_range_self (a.length/2))
    have hp₁ := hInterior _ ⟨half_pos a.length_pos,half_lt_self a.length_pos⟩
    exact disjoint_interior_frontier.le_bot ⟨hp₁,hp₀⟩
  let b : DoubledSeamReturn E T C := ⟨k,hk,a.segment,a.isometry,a.length,a.length_pos,
    hSimple,p,q,hP ▸ a.first,hQ ▸ a.last,by simpa only [← hP,← hQ] using hDifferent,hInterior⟩
  have hTrace : Classes.trace E k = πD '' axisLift Δ c a.firstLift := by
    rw [hP,projection_axisLift]
  refine ⟨b,rfl,rfl,hP,hQ,?_⟩
  change Classes.trace E k ∪ (πD ∘ a.segment) '' Icc 0 a.length = _
  rw [← hTrace]
  apply Subset.antisymm _ (union_subset_union_right _ (image_mono Ioo_subset_Icc_self))
  rintro x (hx | ⟨u,hu,rfl⟩)
  · exact Or.inl hx
  · by_cases h₀ : u = 0
    · rw [h₀]
      exact Or.inl ((projection_axisLift E k p).subset (mem_image_of_mem _ b.first))
    · by_cases hL : u = a.length
      · rw [hL]
        exact Or.inl ((projection_axisLift E k q).subset (mem_image_of_mem _ b.last))
      · have hu' : u ∈ Ioo 0 a.length := ⟨lt_of_le_of_ne hu.1 (Ne.symm h₀),
          lt_of_le_of_ne hu.2 hL⟩
        exact Or.inr ⟨u,hu',rfl⟩

set_option maxHeartbeats 850000 in
-- The original double preserves both endpoint lines and intrinsic quotient fibres.
private theorem actual_signed_return_readout_in_piece_double
    (c : Classes.Primitive Δ) (hc : c ∈ F) (a : ActualSignedCutReturn Δ F z c) :
    letI : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
    letI : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
    ∃ b : DoubledSeamReturn E T C,
      b.support = (πD '' axisLift Δ c a.firstLift) ∪ (πD ∘ a.segment) '' Ioo 0 a.length := by
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
  obtain ⟨b,_,_,_,_,hSupport⟩ :=
    actual_signed_return_readout_in_piece_double_with_axes Δ F hs hd z hz c hc a
  exact ⟨b,hSupport⟩

include hz

set_option maxHeartbeats 850000 in
-- The actual doubled-seam carrier obstruction applies independently to both returned shores.
/-- In one genuine area-(2π) pants piece, two actual returns to
opposite signed shores of one original cuff have intersecting interiors. -/
theorem actual_signed_opposite_shore_returns_intersect
    (hFin : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
    (hArea : canonicalArea Γ C univ = ENNReal.ofReal (2 * Real.pi))
    (c : Classes.Primitive Δ) (hc : c ∈ F) (a b : ActualSignedCutReturn Δ F z c)
    (hS : cutLiftSide Δ z c a.firstLift ≠ cutLiftSide Δ z c b.firstLift) :
    ¬ Disjoint ((π ∘ a.segment) '' Ioo 0 a.length)
      ((π ∘ b.segment) '' Ioo 0 b.length) := by
  let : DiscreteTopology E := wallEvenSL_discrete Γ C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hI hC hK hG z hZ
  intro hDisjoint
  obtain ⟨a',ha⟩ := actual_signed_return_readout_in_piece_double Δ F hs hd z hz c hc a
  obtain ⟨b',hb⟩ := actual_signed_return_readout_in_piece_double Δ F hs hd z hz c hc b
  apply actual_doubled_pants_return_spines_must_meet Γ C hI hC hK hG z hZ hB
    hFin hArea a' b'
  rw [ha,hb,disjoint_union_left,disjoint_union_right,disjoint_union_right]
  have hSide := (actual_cutShore_same_doubleTrace_iff Δ F hs hd z hz c hc _ _
    a.first_frontier b.first_frontier).2 hS
  have hOpen (d : ActualSignedCutReturn Δ F z c) (t : ℝ) (ht : t ∈ Ioo 0 d.length) :
      d.segment t ∈ interior C := component_subset_interior_domain Δ F z (d.open_segment t ht)
  have hSep (d : ActualSignedCutReturn Δ F z c) (g : Δ) (hg : axisLift Δ c g ⊆ frontier C) :
      Disjoint (πD '' axisLift Δ c g) ((πD ∘ d.segment) '' Ioo 0 d.length) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨t,ht,he⟩
    have hOld := frontier_subset_upstairsCut Γ C hI hC hK hG z hZ hB (hg hx)
    have hNew := interior_subset_cutOpen Γ C hI hC hK hG z hZ hB (hOpen d t ht)
    change πD (d.segment t) = πD x at he
    exact hNew (show πD (d.segment t) ∈ cutTrace E T from he.symm ▸ hOld)
  refine ⟨⟨hSide,hSep b _ a.first_frontier⟩,⟨(hSep a _ b.first_frontier).symm,?_⟩⟩
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s,hs',rfl⟩ ⟨t,ht',he⟩
  have he' := original_ambient_projection_eq_of_double_projection_eq Δ F hs hd z hz _ _
    (interior_subset (hOpen b t ht')) (interior_subset (hOpen a s hs')) he
  exact Set.disjoint_left.mp hDisjoint ⟨s,hs',rfl⟩ ⟨t,ht',he'⟩

end WP.Geometry.HyperbolicModel.FiniteCut
