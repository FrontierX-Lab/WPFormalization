import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualStandardWaistCuspSeparation
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualShortWallCuspRegions

/-! A displacement gap on compact original period representatives
separates the full standard end from the original parabolic caps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.V5.Stage1.CoreDoubleSeam
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicModel.FiniteCut
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

set_option maxHeartbeats 950000 in
-- The connected horoballs remain on the side of the original core containing their deep region.
/-- A genuine positive gap on compact waist-band representatives prevents
original cusp caps from meeting the band or its attached exterior. -/
theorem actual_compact_band_disjoint_parabolic_caps_of_displacement
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1)
    (hB : IsCompact (boundary Γ C)) (hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
    (i : BoundaryWall C) (R : ℝ) (hR : 0 ≤ R)
    (K : Set ℍ) (ε d : ℝ) (hd : 0 < d) (hD : 2 * d ≤ ε)
    (hLift : ∀ x, infDist x i.val ≤ R →
      OrbitSurface.projection Γ x ∈ OrbitSurface.projection Γ '' K)
    (hGap : ∀ x ∈ K, ∀ g : Γ, g ≠ 1 → ε ≤ dist x ((g : SL(2, ℝ)) • x)) :
    Disjoint (OrbitSurface.projection Γ ''
      (wallOutside C o ho i ∪ {x : ℍ | infDist x i.val < R})) (parabolicThinPart Γ d) := by
  let π := OrbitSurface.projection Γ
  let L := π '' {x : ℍ | infDist x i.val ≤ R}
  have hGap' (x : ℍ) (hx : π x ∈ L) (g : Γ) (hg : g ≠ 1) :
      ε ≤ dist x ((g : SL(2, ℝ)) • x) := by
    obtain ⟨z,hz,hzQ⟩ := hx
    obtain ⟨y,hy,hyQ⟩ := hLift z hz
    obtain ⟨t,ht⟩ := (OrbitSurface.projection_eq_iff Γ y x).mp (hyQ.trans hzQ)
    change (t : SL(2, ℝ)) • y = x at ht
    let b := t⁻¹ * g * t
    have hb : b ≠ 1 := by
      intro h
      have he : g = t * b * t⁻¹ := by dsimp only [b]; group
      rw [h,mul_one,mul_inv_cancel] at he
      exact hg he
    have h := hGap y hy b hb
    rw [← (isometry_smul ℍ (t : SL(2, ℝ))).dist_eq] at h
    simpa only [b,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,smul_inv_smul,ht] using h
  have hBand : Disjoint L (parabolicThinPart Γ d) := by
    apply disjoint_left.mpr
    rintro q hq ⟨x,hx,g,hne,_,hMove⟩
    have hxL : π x ∈ L := by
      change OrbitSurface.projection Γ x ∈ L
      rwa [hx]
    exact not_lt_of_ge (hD.trans (hGap' x hxL g hne)) hMove
  have hFront : π '' frontier C ⊆ L := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp ((boundaryWall_union C hgeo).symm ▸ hz)
    obtain ⟨g,hg⟩ := unique_actual_wall_is_translate Γ C hInv hc hconv hgeo o ho hOne i j
    have hz' : z ∈ (fun x : ℍ => (g : SL(2, ℝ)) • x) '' i.val := by
      change z ∈ (wallTranslate Γ C hInv g i).val
      rwa [hg]
    obtain ⟨x,hx,rfl⟩ := hz'
    exact ⟨x,(infDist_zero_of_mem hx).trans_le hR,(OrbitSurface.projection_smul Γ g x).symm⟩
  obtain ⟨d₀,hd₀,_,_,_,hInside⟩ :=
    finite_area_convex_core_parabolic_truncation Γ C hInv hc hconv hgeo o ho hB hArea
  have hCap (g : Γ) (hg : g ∈ primitiveParabolics Γ) :
      displacementRegion g d ⊆ interior C := by
    obtain ⟨P,q,hq,hform⟩ := exists_nonzero_parabolic_frame Γ g hg
    have hPre := parabolic_displacement_preconnected P g q d hq hd hform
    let δ := min d d₀
    have hδ : 0 < δ := lt_min hd hd₀
    have hNonempty : (displacementRegion g δ).Nonempty := by
      rw [displacementRegion_horoball P g q δ hδ hform]
      let h := |q| / (2 * Real.sinh δ)
      let z : ℍ := ⟨⟨0,max h 0 + 1⟩,add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one⟩
      have hz : z ∈ horoball q δ := by
        change h < max h 0 + 1
        exact (le_max_left _ _).trans_lt (lt_add_one _)
      exact ⟨P • z,z,hz,rfl⟩
    obtain ⟨y,hy⟩ := hNonempty
    have hyD : y ∈ displacementRegion g d :=
      (show dist y ((g : SL(2, ℝ)) • y) < 2 * δ from hy).trans_le
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0 : ℝ) ≤ 2))
    have hyD₀ : y ∈ displacementRegion g d₀ :=
      (show dist y ((g : SL(2, ℝ)) • y) < 2 * δ from hy).trans_le
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0 : ℝ) ≤ 2))
    have hyC : y ∈ interior C := by
      rw [← preimage_interior Γ C hInv]
      exact hInside ⟨y,rfl,g,hg.1,hg.2.1,hyD₀⟩
    have hSub : displacementRegion g d ⊆ (frontier C)ᶜ := by
      intro x hx hF
      exact disjoint_left.mp hBand (hFront ⟨x,hF,rfl⟩) ⟨x,rfl,g,hg.1,hg.2.1,hx⟩
    rw [compl_frontier_eq_union_interior,hc.isOpen_compl.interior_eq] at hSub
    have hDis : Disjoint (interior C) Cᶜ := disjoint_compl_right.mono_left interior_subset
    rcases hPre.subset_or_subset isOpen_interior hc.isOpen_compl hDis hSub with h | h
    · exact h
    · exact False.elim ((h hyD) (interior_subset hyC))
  have hCaps : parabolicThinPart Γ d ⊆ imageDomain Γ C := by
    intro p hp
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
    obtain ⟨g,hg,hz⟩ := exists_primitive_small_mover_at_lift Γ d z hp
    exact ⟨z,interior_subset (hCap g hg hz),rfl⟩
  rw [image_union,disjoint_union_left]
  have hSmall : π '' {x : ℍ | infDist x i.val < R} ⊆ L := by
    apply image_mono
    intro x hx
    change infDist x i.val ≤ R
    exact (show infDist x i.val < R from hx).le
  refine ⟨?_,hBand.mono_left hSmall⟩
  rw [image_wallOutside_eq_of_single_core_boundary Γ C hInv hc hconv hgeo o ho hOne i]
  exact disjoint_compl_left.mono_right hCaps

end WP.V5.Spectral.SchulzeExact
