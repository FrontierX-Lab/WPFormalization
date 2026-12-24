import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDiskNeighborhood
import Papers.WP.Proof.External.ArbitraryQuotientEssentialAnnulus

/-! The actual embedded cyclic carrier and a slightly extended bounded
meridian retain their original covering sheets. -/

noncomputable section
set_option autoImplicit false
open Function Metric Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.External.ShortLoopStraighteningGeometry
open WP.Topology.ActualEssentialAnnulus

namespace WP.Spectral.RelativeGeodesic

/-- The actual cyclic projection remains an open embedding around a
compact embedded carrier and keeps any prescribed open restrictions. -/
theorem exists_open_original_cyclic_carrier_sheet
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ)
    (A : Set (OrbitSurface (Subgroup.zpowers (γ : SL(2, ℝ))))) (hA : IsCompact A)
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) :
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    InjOn p A → p '' A ⊆ U →
    ∃ V : Set (OrbitSurface K), IsOpen V ∧ A ⊆ V ∧ p '' V ⊆ U ∧ InjOn p V ∧
      IsOpenEmbedding (fun x : V => p x.val) := by
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
  change InjOn p A → p '' A ⊆ U → _
  intro hInj hIn
  have hp := cyclic_projection_local_homeomorph Γ γ
  obtain ⟨W,hW,hAW,hIW⟩ := exists_open_local_injOn_neighborhood_of_compact p p.continuous hp.isLocallyInjective hA hInj
  let V := W ∩ p ⁻¹' U
  have hV : IsOpen V := hW.inter (hU.preimage p.continuous)
  have hIV : InjOn p V := hIW.mono inter_subset_left
  refine ⟨V,hV,fun x hx => ⟨hAW hx,hIn (mem_image_of_mem p hx)⟩,?_,hIV,?_⟩
  · exact (image_mono (show V ⊆ p ⁻¹' U from inter_subset_right)).trans (image_preimage_subset p U)
  · exact (hp.comp hV.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
      (fun x y hxy => Subtype.ext (hIV x.property y.property hxy))

/-- The original meridian segment extends a little past both feet in a
single open sheet. Clamping gives a genuinely bounded projected test. -/
theorem exists_extended_bounded_meridian_in_open_sheet
    {X : Type*} [TopologicalSpace X] (q : ℝ → X) (hq : Continuous q)
    (U : Set X) (hU : IsOpen U) {u v : ℝ} (huv : u ≤ v)
    (hTrack : MapsTo q (Icc u v) U) :
    ∃ l r : ℝ, l < u ∧ v < r ∧ MapsTo q (Icc l r) U ∧
      range (fun t => q (max l (min r t))) ⊆ U := by
  have hAtU : q u ∈ U := hTrack ⟨le_rfl,huv⟩
  have hAtV : q v ∈ U := hTrack ⟨huv,le_rfl⟩
  obtain ⟨ε,hε,hLeft⟩ := Metric.mem_nhds_iff.mp ((hU.preimage hq).mem_nhds hAtU)
  obtain ⟨δ,hδ,hRight⟩ := Metric.mem_nhds_iff.mp ((hU.preimage hq).mem_nhds hAtV)
  let l := u - ε / 2
  let r := v + δ / 2
  have hlu : l < u := by dsimp [l]; linarith
  have hvr : v < r := by dsimp [r]; linarith
  have hlr := hlu.trans_le (huv.trans hvr.le)
  have hFull : MapsTo q (Icc l r) U := by
    intro t ht
    rcases lt_or_ge t u with h | h
    · apply hLeft
      rw [mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith [ht.1,show l = u-ε/2 from rfl],by linarith⟩
    · rcases le_or_gt t v with h' | h'
      · exact hTrack ⟨h,h'⟩
      · apply hRight
        rw [mem_ball,Real.dist_eq,abs_lt]
        exact ⟨by linarith,by linarith [ht.2,show r = v+δ/2 from rfl]⟩
  refine ⟨l,r,hlu,hvr,hFull,?_⟩
  rintro _ ⟨t,rfl⟩
  exact hFull ⟨le_max_left _ _,max_le hlr.le (min_le_left _ _)⟩

end WP.Spectral.RelativeGeodesic
