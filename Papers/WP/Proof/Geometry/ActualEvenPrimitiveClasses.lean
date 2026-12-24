import Papers.WP.Proof.Geometry.ActualEvenPrimitiveAxes

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open PrimitiveAxisBridge Axial Axial.Uniqueness WP.External.HyperbolicPacking

/-- A true conjugator between ANY two original closed-C primitive axes is an old group element. -/
lemma even_axis_conjugator_mem_old (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (c : wallEvenSL Γ C o ho)
    (hrel : (((deckEquiv Γ).symm v.deck : Γ) : SL(2, ℝ)) =
        (c : SL(2, ℝ)) * ((deckEquiv Γ).symm u.deck : Γ) * (c : SL(2, ℝ))⁻¹ ∨
      (((deckEquiv Γ).symm v.deck : Γ) : SL(2, ℝ)) =
        (c : SL(2, ℝ)) * (((deckEquiv Γ).symm u.deck : Γ) : SL(2, ℝ))⁻¹ *
          (c : SL(2, ℝ))⁻¹) : (c : SL(2, ℝ)) ∈ Γ := by
  let g := (deckEquiv Γ).symm u.deck
  let k := (deckEquiv Γ).symm v.deck
  have hu : u.deck = deckEquiv Γ g := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hv : v.deck = deckEquiv Γ k := ((deckEquiv Γ).apply_symm_apply v.deck).symm
  have hgu (t : ℝ) : (g : SL(2, ℝ)) • u.axis t = u.axis (t + u.period) := by
    simpa only [hu, deckEquiv_apply] using! u.translates t
  have hkv (t : ℝ) : (k : SL(2, ℝ)) • v.axis t = v.axis (t + v.period) := by
    simpa only [hv, deckEquiv_apply] using! v.translates t
  have hCu := primitiveAxis_range_subset Γ C hi hc hconv ⟨o, interior_subset ho⟩ u
  have hCv := primitiveAxis_range_subset Γ C hi hc hconv ⟨o, interior_subset ho⟩ v
  have hcx : (c : SL(2, ℝ)) • u.axis 0 ∈ C := by
    rcases hrel with hrel | hrel
    · have hca : Isometry (fun t => (c : SL(2, ℝ)) • u.axis t) :=
        (isometry_smul ℍ (c : SL(2, ℝ))).comp u.isometry
      have hct (t : ℝ) : (k : SL(2, ℝ)) • ((c : SL(2, ℝ)) • u.axis t) =
          (c : SL(2, ℝ)) • u.axis (t + u.period) := by
        rw [hrel, mul_smul, mul_smul, inv_smul_smul, hgu]
      obtain ⟨s, hs⟩ := FreeLoops.axes_eq_shift k _ v.axis hca v.isometry u.period v.period
        u.period_pos v.period_pos hct hkv
      have hh := hs (-s)
      simp only [neg_add_cancel] at hh
      exact hh ▸ hCv (mem_range_self (-s))
    · have hrev : Isometry (fun t : ℝ => u.axis (-t)) := u.isometry.comp
        (Isometry.of_dist_eq (fun s t => by simp only [dist_neg_neg]))
      have hca : Isometry (fun t : ℝ => (c : SL(2, ℝ)) • u.axis (-t)) :=
        (isometry_smul ℍ (c : SL(2, ℝ))).comp hrev
      have hct (t : ℝ) : (k : SL(2, ℝ)) • ((c : SL(2, ℝ)) • u.axis (-t)) =
          (c : SL(2, ℝ)) • u.axis (-(t + u.period)) := by
        rw [hrel, mul_smul, mul_smul, inv_smul_smul,
          inverse_axis_translates g u.axis u.period hgu]
      obtain ⟨s, hs⟩ := FreeLoops.axes_eq_shift k _ v.axis hca v.isometry u.period v.period
        u.period_pos v.period_pos hct hkv
      have hh := hs (-s)
      simp only [neg_add_cancel, neg_zero] at hh
      exact hh ▸ hCv (mem_range_self (-s))
  exact even_element_mem_old Γ C hi hc hconv hgeo o ho c (u.axis 0) (hCu (mem_range_self 0)) hcx

lemma promoteClosedCutAxis_relation (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (hrel : conjugateOrInverse u.deck v.deck) :
    conjugateOrInverse (promoteClosedCutAxis Γ C hi hc hconv hgeo o ho u).deck
      (promoteClosedCutAxis Γ C hi hc hconv hgeo o ho v).deck := by
  let E := wallEvenSL Γ C o ho
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  let ι := wallEvenSLInclusion Γ C o ho
  have hdu : (promoteClosedCutAxis Γ C hi hc hconv hgeo o ho u).deck =
      deckEquiv E (wallEvenSLInclusion Γ C o ho ((deckEquiv Γ).symm u.deck)) :=
    (promoteClosedCutAxis_data Γ C hi hc hconv hgeo o ho u).2.2
  have hdv : (promoteClosedCutAxis Γ C hi hc hconv hgeo o ho v).deck =
      deckEquiv E (wallEvenSLInclusion Γ C o ho ((deckEquiv Γ).symm v.deck)) :=
    (promoteClosedCutAxis_data Γ C hi hc hconv hgeo o ho v).2.2
  obtain ⟨c, h | h⟩ := conjugateOrInverse_pullback Γ hrel
  · refine ⟨deckEquiv E (ι c), Or.inl ?_⟩
    rw [hdu, hdv]
    simpa only [map_mul, map_inv] using congrArg (fun γ : Γ => deckEquiv E (ι γ)) h
  · refine ⟨deckEquiv E (ι c), Or.inr ?_⟩
    rw [hdu, hdv]
    simpa only [map_mul, map_inv] using congrArg (fun γ : Γ => deckEquiv E (ι γ)) h

/-- No NEW unoriented conjugacy of the promoted raw axes is created in the actual even group. -/
theorem promoteClosedCutAxis_relation_reflected (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (hrel : conjugateOrInverse (promoteClosedCutAxis Γ C hi hc hconv hgeo o ho u).deck
      (promoteClosedCutAxis Γ C hi hc hconv hgeo o ho v).deck) :
    conjugateOrInverse u.deck v.deck := by
  let E := wallEvenSL Γ C o ho
  let : IsCancelSMul E ℍ := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  have hdu : (promoteClosedCutAxis Γ C hi hc hconv hgeo o ho u).deck =
      deckEquiv E (wallEvenSLInclusion Γ C o ho ((deckEquiv Γ).symm u.deck)) :=
    (promoteClosedCutAxis_data Γ C hi hc hconv hgeo o ho u).2.2
  have hdv : (promoteClosedCutAxis Γ C hi hc hconv hgeo o ho v).deck =
      deckEquiv E (wallEvenSLInclusion Γ C o ho ((deckEquiv Γ).symm v.deck)) :=
    (promoteClosedCutAxis_data Γ C hi hc hconv hgeo o ho v).2.2
  obtain ⟨c, h | h⟩ := conjugateOrInverse_pullback E hrel
  · simp only [hdu, hdv, MulEquiv.symm_apply_apply] at h
    have hSL := congrArg (fun d : E => (d : SL(2, ℝ))) h
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, wallEvenSLInclusion_matrix] at hSL
    have hcΓ := even_axis_conjugator_mem_old Γ C hi hc hconv hgeo o ho u v c (Or.inl hSL)
    let cΓ : Γ := ⟨c, hcΓ⟩
    have hΓ : (deckEquiv Γ).symm v.deck =
        cΓ * (deckEquiv Γ).symm u.deck * cΓ⁻¹ := Subtype.ext hSL
    refine ⟨deckEquiv Γ cΓ, Or.inl ?_⟩
    simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using congrArg (deckEquiv Γ) hΓ
  · simp only [hdu, hdv, MulEquiv.symm_apply_apply] at h
    have hSL := congrArg (fun d : E => (d : SL(2, ℝ))) h
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, wallEvenSLInclusion_matrix] at hSL
    have hcΓ := even_axis_conjugator_mem_old Γ C hi hc hconv hgeo o ho u v c (Or.inr hSL)
    let cΓ : Γ := ⟨c, hcΓ⟩
    have hΓ : (deckEquiv Γ).symm v.deck =
        cΓ * ((deckEquiv Γ).symm u.deck)⁻¹ * cΓ⁻¹ := Subtype.ext hSL
    refine ⟨deckEquiv Γ cΓ, Or.inr ?_⟩
    simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using congrArg (deckEquiv Γ) hΓ

/-- The actual quotient map on ALL old unoriented primitive classes. -/
def promotePrimitiveClass (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) :
    Classes.Primitive Γ → Classes.Primitive (wallEvenSL Γ C o ho) :=
  Quotient.map (promoteClosedCutAxis Γ C hi hc hconv hgeo o ho)
    (fun u v h => promoteClosedCutAxis_relation Γ C hi hc hconv hgeo o ho u v h)

lemma promotePrimitiveClass_classOf (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (u : PrimitiveAxis (DeckGroup Γ) univ) :
    promotePrimitiveClass Γ C hi hc hconv hgeo o ho (Classes.classOf Γ u) =
      Classes.classOf (wallEvenSL Γ C o ho)
        (promoteClosedCutAxis Γ C hi hc hconv hgeo o ho u) := rfl

theorem promotePrimitiveClass_injective (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) :
    Function.Injective (promotePrimitiveClass Γ C hi hc hconv hgeo o ho) := by
  intro c d
  refine Quotient.inductionOn₂ c d ?_
  intro u v he
  apply Quotient.sound
  exact promoteClosedCutAxis_relation_reflected Γ C hi hc hconv hgeo o ho u v (Quotient.exact he)

end WP.Geometry.HyperbolicModel.ConvexDomain
