import Papers.WP.Proof.Geometry.ActualSelectedPieceContactBand
import Papers.WP.Proof.Geometry.ActualCarrierTwoPeriodicLines
import Papers.WP.Proof.Geometry.ActualFiniteCutCanonicalArea

/-! A true cut component of an original nonempty multicurve has genuine
geodesic boundary and its actual finite-area intrinsic group is noncyclic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial.CyclicCoordinates WP.V5.Stage1.CyclicFaces

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]
variable (F : Finset (Classes.Primitive Γ))
variable (hs : ∀ c ∈ F,
  InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
    (Ico 0 (Classes.length Γ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
variable (z : ℍ) (hz : z ∈ cutOpen Γ F)

local notation "Π" => pieceGroup Γ F z
local notation "C" => pieceDomain Γ F z
local notation "S" => pieceBoundaryLiftLines Γ F z

include hz in
/-- Each actual component cut from a nonempty original multicurve has
nonempty geometric frontier in the upstairs plane. -/
theorem selected_piece_frontier_nonempty (hF : F.Nonempty) : (frontier C).Nonempty := by
  let : PreconnectedSpace ℍ := planeCoordinates.symm.surjective.denseRange.preconnectedSpace
    planeCoordinates.symm.continuous
  by_contra! hEmpty
  have hClopen := isClopen_iff_frontier_eq_empty.mpr hEmpty
  have hzC : z ∈ C := subset_closure (mem_cutComponent Γ F z hz)
  have hUniv := hClopen.eq_univ ⟨z,hzC⟩
  have hInterior := pieceDomain_interior_eq_component Γ F z hz
  rw [hUniv,interior_univ] at hInterior
  obtain ⟨c,hc⟩ := hF
  let x := (Classes.representative Γ c).axis 0
  have hxUp : x ∈ upstairsCut Γ F := ⟨c,hc,x,mem_range_self 0,rfl⟩
  exact (cutComponent_subset Γ F z (hInterior ▸ mem_univ x)) hxUp

section

include hs hd hz

set_option maxHeartbeats 900000 in
-- A cyclic chamber can carry only one boundary axis, so arbitrary Fermi widths embed there.
/-- Every actual finite-area cut piece with nonempty geodesic boundary
has a noncyclic intrinsic group, proved on the original metric area. -/
theorem selected_piece_not_isCyclic_of_finite_area_boundary
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤) (hFront : (frontier C).Nonempty) : ¬ IsCyclic Π := by
  intro hCyc
  let : IsCyclic Π := hCyc
  let : PathConnectedSpace ℍ := planeCoordinates.symm.pathConnectedSpace
  obtain ⟨p,hp⟩ := hFront
  have hpCut := pieceDomain_frontier_subset_cut Γ F z hz hp
  rw [upstairsCut_eq_union] at hpCut
  obtain ⟨A,hA⟩ := mem_iUnion.mp hpCut
  obtain ⟨hAF,hpA⟩ := mem_iUnion.mp hA
  obtain ⟨c,hc,g,rfl⟩ := hAF
  have hcFront := cut_lift_whole_frontier Γ F hs hd z hz c hc g _ hpA hp
  have hAll (A B : Set ℍ) (hA : A ∈ S) (hB : B ∈ S) : A = B := by
    by_contra hne
    have hFrontA := hA.2
    have hFrontB := hB.2
    obtain ⟨d,hdF,h,rfl⟩ := hA.1
    obtain ⟨e,heF,k,rfl⟩ := hB.1
    let gA : Π := ⟨cutLiftGenerator Γ d h,cutLiftGenerator_mem_pieceGroup Γ F hs hd z hz
      d hdF h hFrontA⟩
    let gB : Π := ⟨cutLiftGenerator Γ e k,cutLiftGenerator_mem_pieceGroup Γ F hs hd z hz
      e heF k hFrontB⟩
    have hPath (q : ℍ) : JoinedIn (OrbitSurface.projection Π ⁻¹' univ) z q := by
      rw [preimage_univ,joinedIn_univ]
      exact PathConnectedSpace.joined z q
    have hNon := subregionDeckGroup_not_isCyclic_of_two_periodic_lines Π univ z (mem_univ _)
      gA gB (cutLiftAxis Γ d h) (cutLiftAxis Γ e k)
      (cutLiftAxis_isometry Γ d h) (cutLiftAxis_isometry Γ e k)
      (Classes.length Γ d) (Classes.length Γ e) 0 0 (Classes.length_pos Γ d)
      (Classes.length_pos Γ e) (cutLiftGenerator_translates Γ d h)
      (cutLiftGenerator_translates Γ e k)
      (subset_univ _) (subset_univ _) (hPath _) (hPath _)
      (by simpa only [cutLiftAxis_range] using hne)
    exact hNon inferInstance
  let A := (OrbitSurface.area Π (imageDomain Π C)).toReal
  let len := Classes.length Γ c
  have hLen : 0 < len := Classes.length_pos Γ c
  let u := A/len+2
  have hArea : 0 ≤ A := ENNReal.toReal_nonneg
  have hu : 1 < u := by dsimp only [u]; linarith only [div_nonneg hArea hLen.le]
  let R := Real.arcosh u
  have hR : 0 < R := Real.arcosh_pos hu
  have hM : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ∀ x ∈ A, ∀ y ∈ B, 2 * R ≤ dist x y := by
    intro A hA B hB hn
    exact (hn (hAll A B hA hB)).elim
  have hBound := selected_piece_contact_front_length_le_area Γ F hs hd z hz R hR hM c hc g
    hcFront (pieceDomain_finite_area Γ hFinite F z hz)
  change len * Real.cosh R ≤ A + len at hBound
  rw [show Real.cosh R = u from Real.cosh_arcosh hu.le] at hBound
  dsimp only [u] at hBound
  rw [mul_add,mul_div_cancel₀ _ hLen.ne'] at hBound
  linarith only [hBound,hLen]

end

end WP.Geometry.HyperbolicModel.FiniteCut
