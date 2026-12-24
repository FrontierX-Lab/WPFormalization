import Papers.WP.Proof.Topology.PlanarOuterArcParameters
import Math.Topology.CompactClosedGluing

noncomputable section
open Set Schoenflies
open WP.Topology.PlanarSquareSecondCuts WP.Topology.PlanarSquareOuterArc
open WP.Topology.PlanarArcParameters WP.Topology.PlanarOuterArcParameters
open WP.Topology.PlanarCrosscutClosedCells

namespace WP.Topology.PlanarCellExtensions

lemma image_closedRegion (F : Plane ≃ₜ Plane) (C : Set Plane) :
    F '' closedRegion C = closedRegion (F '' C) := by
  rw [closedRegion, image_union, PlanarSquareNormalization.image_inside]

/-- An ambient extension with specified parametrizations on both connectors,
and the identity on the common three sides of the inner square. -/
theorem exists_cell_extension
    {Cs As Bs Ct At Bt : Set Plane} {ls rs lt rt s : ℝ}
    (hls : ls < -1) (hrs : 1 < rs) (hlt : lt < -1) (hrt : 1 < rt)
    (hcs : IsCrosscut Cs (segment ℝ (Plane.mk ls 0) (Plane.mk rs 0)) (Plane.mk ls 0) (Plane.mk rs 0))
    (hct : IsCrosscut Ct (segment ℝ (Plane.mk lt 0) (Plane.mk rt 0)) (Plane.mk lt 0) (Plane.mk rt 0))
    (hcuts : IsCutPair Cs (Plane.mk ls 0) (Plane.mk rs 0) As Bs)
    (hcutt : IsCutPair Ct (Plane.mk lt 0) (Plane.mk rt 0) At Bt)
    (hs : s ≠ 0)
    (h2s : IsCrosscut (As ∪ segment ℝ (Plane.mk ls 0) (Plane.mk rs 0)) (threeSides s) leftPoint rightPoint)
    (h2t : IsCrosscut (At ∪ segment ℝ (Plane.mk lt 0) (Plane.mk rt 0)) (threeSides s) leftPoint rightPoint) :
    ∃ F : Plane ≃ₜ Plane,
      F '' closedRegion (outerArc As ls rs ∪ threeSides s) =
        closedRegion (outerArc At lt rt ∪ threeSides s) ∧
      (∀ t ∈ unitInterval, F ((leftParameter ls hls).map t) = (leftParameter lt hlt).map t) ∧
      (∀ t ∈ unitInterval, F ((rightParameter rs hrs).map t) = (rightParameter rt hrt).map t) ∧
      (∀ x ∈ threeSides s, F x = x) ∧ F '' As = At := by
  let a := ArcParameter.chosen hcuts.fst
  let b := ArcParameter.chosen hcutt.fst
  obtain ⟨F,hF,himage⟩ := exists_plane_homeomorph_of_loops
    (cellLoop_isLoop hls hrs hcs hcuts s hs a h2s)
    (cellLoop_isLoop hlt hrt hct hcutt s hs b h2t)
  have hboundary : F '' (outerArc As ls rs ∪ threeSides s) = outerArc At lt rt ∪ threeSides s := by
    simpa only [cellLoop_image] using himage
  have hmid : ∀ t ∈ unitInterval, F (a.map t) = b.map t := by
    intro t ht
    have hm : (t + 1) / 8 ∈ unitInterval := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    simpa only [cellLoop_middle _ _ _ _ _ _ _ ht] using hF ((t+1)/8) hm
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · rw [image_closedRegion,hboundary]
  · intro t ht
    have hm : t / 8 ∈ unitInterval := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    simpa only [cellLoop_left _ _ _ _ _ _ _ ht] using hF (t/8) hm
  · intro t ht
    have hm : (t + 1) / 4 ∈ unitInterval := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    simpa only [cellLoop_right _ _ _ _ _ _ _ ht] using hF ((t+1)/4) hm
  · intro x hx
    rw [← (innerParameter s hs).image_eq] at hx
    obtain ⟨t,ht,rfl⟩ := hx
    simpa only [cellLoop_inner _ _ _ _ _ _ _ ht] using hF ((t+1)/2) (shift_half_mem ht)
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [← a.image_eq] at hx
      obtain ⟨t,ht,rfl⟩ := hx
      rw [hmid t ht]
      exact b.mapsTo ht
    · intro hy
      rw [← b.image_eq] at hy
      obtain ⟨t,ht,rfl⟩ := hy
      exact ⟨a.map t,a.mapsTo ht,hmid t ht⟩

end WP.Topology.PlanarCellExtensions
