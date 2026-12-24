import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineFractionLocalization

/-! Shrinking around the generic fibre: individual affine open charts
spread, and an arbitrary open covering the fibre covers a principal localization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X S : Scheme.{0}} (q : X ⟶ S) (U : X.Opens)

/-- Affineness of the inverse image of an open under a base change is
affineness of the base change of that open. -/
theorem actualAffineOpen_preimage_iff_pullback {T : Scheme.{0}} (t : T ⟶ S) :
    IsAffineOpen (pullback.fst q t ⁻¹ᵁ U) ↔ IsAffine (pullback (U.ι ≫ q) t) := by
  let i := pullback.snd U.ι (pullback.fst q t)
  have hi : i.opensRange = pullback.fst q t ⁻¹ᵁ U := by
    unfold i
    rw [Scheme.Hom.opensRange_pullbackSnd, U.opensRange_ι]
  let e := pullbackRightPullbackFstIso q t U.ι
  constructor
  · intro h
    rw [← hi] at h
    let _ : IsAffine i.opensRange.toScheme := h
    let E := IsOpenImmersion.isoOfRangeEq i i.opensRange.ι (by
      exact Subtype.range_val.symm)
    exact IsAffine.of_isIso (e.inv ≫ E.hom)
  · intro h
    let _ : IsAffine (pullback U.ι (pullback.fst q t)) := IsAffine.of_isIso e.hom
    rw [← hi]
    exact isAffineOpen_opensRange i

variable (B K : Type) [CommRing B] [IsDomain B] [Field K] [Algebra B K] [IsFractionRing B K]
    (p : X ⟶ Spec (CommRingCat.of B)) [IsProper p]

/-- An open affine after passage to the fraction field is affine over
a nonempty principal localization, without choosing affine coordinates. -/
theorem exists_actualAffineOpen_over_principalOpen [IsNoetherianRing B]
    (h : IsAffineOpen (pullback.fst p (Spec.algebraMap B K) ⁻¹ᵁ U)) :
    ∃ a : B, a ≠ 0 ∧
      IsAffineOpen (pullback.fst p (Spec.algebraMap B (Localization.Away a)) ⁻¹ᵁ U) := by
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let _ : IsNoetherian X := ⟨⟩
  let _ : NoetherianSpace ↥U.toScheme := U.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let _ : QuasiCompact U.ι := ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  obtain ⟨a, ha, h'⟩ := exists_actualAffine_over_principalOpen B K (U.ι ≫ p)
    ((actualAffineOpen_preimage_iff_pullback p U _).mp h)
  exact ⟨a, ha, (actualAffineOpen_preimage_iff_pullback p U _).mpr h'⟩

omit [IsProper p] [IsDomain B] in
/-- The image of the generic fibre lies over every nonzero basic open. -/
theorem actualGenericProjection_mem_basicOpen (a : B) (ha : a ≠ 0)
    (x : ↥(pullback p (Spec.algebraMap B K))) :
    p (pullback.fst p (Spec.algebraMap B K) x) ∈ PrimeSpectrum.basicOpen a := by
  rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
    Subsingleton.elim (pullback.snd p (Spec.algebraMap B K) x) (IsLocalRing.closedPoint K)]
  change algebraMap B K a ∉ (IsLocalRing.closedPoint K).asIdeal
  rw [show (IsLocalRing.closedPoint K).asIdeal = ⊥ from IsLocalRing.maximalIdeal_eq_bot,
    Ideal.mem_bot]
  exact fun h => ha ((IsFractionRing.injective B K) (h.trans (map_zero _).symm))

omit [IsDomain B] [IsFractionRing B K] in
/-- Any open containing the entire generic fibre contains the fibrewise
inverse image of a nonempty principal open, by closedness of a proper map. -/
theorem exists_actualPrincipalOpen_inside_genericNeighbourhood (W : X.Opens)
    (h : ∀ x : ↥(pullback p (Spec.algebraMap B K)), pullback.fst p (Spec.algebraMap B K) x ∈ W) :
    ∃ a : B, a ≠ 0 ∧ p ⁻¹ᵁ (PrimeSpectrum.basicOpen a) ≤ W := by
  let t := Spec.algebraMap B K
  let z := IsLocalRing.closedPoint K
  let V : (Spec (CommRingCat.of B)).Opens :=
    ⟨(p '' (W : Set X)ᶜ)ᶜ, (p.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  have hz : t z ∈ V := by
    rintro ⟨x, hx, he⟩
    obtain ⟨y, hy, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := p) (g := t) x z he
    exact hx (hy ▸ h y)
  obtain ⟨_, ⟨a, rfl⟩, ha : t z ∈ PrimeSpectrum.basicOpen a,
      hav : PrimeSpectrum.basicOpen a ≤ V⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz V.isOpen
  refine ⟨a, ?_, ?_⟩
  · intro hzero
    exact ha (hzero.symm ▸ Ideal.zero_mem _)
  · intro x hx
    by_contra hn
    exact (hav (show p x ∈ PrimeSpectrum.basicOpen a from hx)) ⟨x, hn, rfl⟩

end WP.AlgebraicGeometry.MarkedCurves
