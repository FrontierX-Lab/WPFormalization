import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinVertexStar

/-! The original closed edge parameter is identified with the affine
longitudinal parameter in the actual lifted Klein edge. Reparametrizing
the ribbon this way leaves every zero-level original point unchanged. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

private theorem affine_segment_coeff (a b : ℂ) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    a + r • (b-a) ∈ segment ℝ a b := by
  refine ⟨1-r,r,sub_nonneg.mpr hr.2,hr.1,sub_add_cancel _ _,?_⟩
  rw [sub_smul,one_smul,smul_sub]
  abel

private def unitInterval_segment_homeomorph (a b : ℂ) (hab : a ≠ b) :
    I ≃ₜ segment ℝ a b := by
  let f (r : I) : segment ℝ a b := ⟨a + r.val • (b-a),affine_segment_coeff _ _ _ r.property⟩
  have hf : Continuous f := (continuous_const.add (continuous_subtype_val.smul continuous_const)).subtype_mk _
  have hi : Injective f := by
    intro s t he
    have h' : s.val • (b-a) = t.val • (b-a) := add_left_cancel (congrArg Subtype.val he)
    have h0 : (s.val - t.val) • (b-a) = 0 := by rw [sub_smul,h',sub_self]
    exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hab.symm)))
  have hs : Surjective f := by
    intro p
    obtain ⟨s,t,hs,ht,hst,he⟩ := p.property
    refine ⟨⟨t,ht,by linarith⟩,Subtype.ext ?_⟩
    change a + t • (b-a) = p.val
    rw [←he,show s = 1-t by linarith,sub_smul,one_smul,smul_sub]
    abel
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi,hs⟩) hf

/-- For each original genuine edge, the zero section can be parametrized
by an exact affine Klein coordinate with both given endpoints retained.
This provides the common linear tangent coordinate for rail blending. -/
theorem exists_actual_klein_edge_parameter (a : ℝ → ℍ) (ha : Isometry a)
    (s t : ℝ) (hst : s < t) :
    ∃ E : Icc s t ≃ₜ I,
      (∀ p, klein (a p.val) = klein (a s) + (E p).val • (klein (a t) - klein (a s))) ∧
      E ⟨s,le_rfl,hst.le⟩ = 0 ∧ E ⟨t,hst.le,le_rfl⟩ = 1 := by
  let A := klein (a s)
  let B := klein (a t)
  have hAB : A ≠ B := fun h => hst.ne (ha.injective (klein_injective h))
  let f : Icc s t → ℂ := fun p => klein (a p.val)
  have hf : Continuous f := continuous_klein.comp (ha.continuous.comp continuous_subtype_val)
  have hi : Injective f := klein_injective.comp (ha.injective.comp Subtype.val_injective)
  have hR : range f = segment ℝ A B := by
    have hImg : range f = klein '' (a '' Icc s t) := by
      ext y
      constructor
      · rintro ⟨p,rfl⟩
        exact ⟨a p.val,mem_image_of_mem a p.property,rfl⟩
      · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
        exact ⟨⟨p,hp⟩,rfl⟩
    rw [hImg,←uIcc_of_le hst.le]
    exact klein_image_isometric_interval a ha s t
  let : CompactSpace (Icc s t) := isCompact_iff_compactSpace.mp isCompact_Icc
  let E₀ := (hf.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hR)
  let E₁ := unitInterval_segment_homeomorph A B hAB
  let E := E₀.trans E₁.symm
  have hE (p : Icc s t) : f p = A + (E p).val • (B-A) := by
    have hBack := E₁.apply_symm_apply (E₀ p)
    exact (congrArg Subtype.val hBack).symm
  refine ⟨E,hE,?_,?_⟩
  · apply E₁.injective
    apply Subtype.ext
    change A + (E ⟨s,le_rfl,hst.le⟩).val • (B-A) = A + (0:ℝ) • (B-A)
    rw [←hE ⟨s,le_rfl,hst.le⟩,zero_smul,add_zero]
  · apply E₁.injective
    apply Subtype.ext
    change A + (E ⟨t,hst.le,le_rfl⟩).val • (B-A) = A + (1:ℝ) • (B-A)
    rw [←hE ⟨t,hst.le,le_rfl⟩,one_smul,add_sub_cancel]

end WP.V5.Stage1.GeodesicNeighborhood
