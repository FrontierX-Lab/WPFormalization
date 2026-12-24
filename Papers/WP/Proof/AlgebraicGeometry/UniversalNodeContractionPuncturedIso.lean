import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeContractionCoordinateOpen

/-! Above the complement of the original closed node ideal, the whole expansion contracts isomorphically. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

private theorem contractionRestrict_of_pullback
    {A S W T : Scheme} (f : W ⟶ A) (a : T ⟶ W) (b : S ⟶ A) (g : T ⟶ S)
    [IsOpenImmersion b] [IsIso g] (h : IsPullback g a b f) :
    IsIso (f ∣_ b.opensRange) := by
  apply (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _) (morphismRestrictOpensRange f b)).mpr
  change IsIso (pullback.snd f b)
  rw [← isIso_comp_left_iff h.flip.isoPullback.hom, h.flip.isoPullback_hom_snd]
  infer_instance

/-- The complement of the closed subscheme where both original nodal coordinates vanish. -/
def originalNodePuncturedOpen : (Spec (CommRingCat.of (OriginalRing u v))).Opens :=
  ⨆ b : Bool, (coordinateOpen (u * v) b).opensRange

theorem mem_originalNodePuncturedOpen_iff (x : PrimeSpectrum (OriginalRing u v)) :
    x ∈ originalNodePuncturedOpen u v ↔
      branchCoordinate (u * v) false ∉ x.asIdeal ∨ branchCoordinate (u * v) true ∉ x.asIdeal := by
  rw [originalNodePuncturedOpen, TopologicalSpace.Opens.mem_iSup]
  constructor
  · rintro ⟨b, hb⟩
    change x ∈ Set.range (coordinateOpen (u * v) b) at hb
    rw [coordinateOpen_range] at hb
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
  · intro h
    rcases h with h | h
    · refine ⟨false, ?_⟩
      change x ∈ Set.range (coordinateOpen (u * v) false)
      rwa [coordinateOpen_range]
    · refine ⟨true, ?_⟩
      change x ∈ Set.range (coordinateOpen (u * v) true)
      rwa [coordinateOpen_range]

/-- The actual contraction is an isomorphism on the complement of the original closed node ideal. -/
theorem contraction_onPuncturedOpen_isIso : IsIso (contraction u v ∣_ originalNodePuncturedOpen u v) := by
  let U := fun b : Bool => (coordinateOpen (u * v) b).opensRange
  let 𝒰 := Scheme.Opens.iSupOpenCover U
  change IsIso (contraction u v ∣_ ⨆ b, U b)
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := .isomorphisms _) 𝒰).mpr fun b => ?_
  refine (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _)
    ((morphismRestrictRestrict ..).symm ≪≫ morphismRestrictOpensRange ..)).mp ?_
  have hRange : Scheme.Opens.ι (⨆ b, U b) ''ᵁ (𝒰.f b).opensRange = U b := by
    simp only [Scheme.Opens.iSupOpenCover, 𝒰, ← Scheme.Hom.opensRange_comp,
      Scheme.homOfLE_ι, Scheme.Opens.opensRange_ι]
  have hIso : IsIso (contraction u v ∣_ U b) := by
    cases b
    · let : IsIso (Spec.map (CommRingCat.ofHom (rightContractionXLocalEquiv u v).toRingHom)) :=
        isIso_SpecMap_iff.mpr (rightContractionXLocalEquiv u v).bijective
      exact contractionRestrict_of_pullback _ _ _ _ (contraction_onX_isPullback u v)
    · let : IsIso (Spec.map (CommRingCat.ofHom (leftContractionYLocalEquiv u v).toRingHom)) :=
        isIso_SpecMap_iff.mpr (leftContractionYLocalEquiv u v).bijective
      exact contractionRestrict_of_pullback _ _ _ _ (contraction_onY_isPullback u v)
  rwa [hRange]

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
