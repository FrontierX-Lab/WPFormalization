import Papers.WP.Proof.AlgebraicGeometry.ActualAffineOpenGenericShrink
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneLocalizedAffinePositiveSections

/-! Spreading a positive affine nonvanishing cover from the actual
generic fibre, with the same line, frames and ambient family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} {ι : Type} {M : X.Modules}

/-- Every point lies in an affine nonvanishing open of a positive power of
the inherited line on the indicated base change. -/
abbrev ActualPositivePowerCover (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j)) (f : Y ⟶ X) :=
  ∀ y : Y, ∃ (d : ℕ) (_ : 0 < d)
    (s : actualZariskiLinePowerSections (fun i => f ⁻¹ᵁ O i)
      (actualZariskiGluedLine_restrictTransition O u f) d),
    IsAffineOpen (actualZariskiLinePowerSections_nonvanishing _ _ s) ∧
      y ∈ actualZariskiLinePowerSections_nonvanishing _ _ s

variable (B K : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B]
    [Field K] [Algebra B K] [IsFractionRing B K] (p : X ⟶ Spec (CommRingCat.of B))
    [IsProper p] (O : ι → X.Opens)
    (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev f := pullback.fst p (Spec.algebraMap B K)

set_option maxHeartbeats 1600000 in
-- The numerator may require a principal shrink before its nonvanishing open is affine.
/-- Every point of the generic fibre has an affine positive chart coming
from a section on the whole original proper model. -/
theorem actualRankOneGeneric_affineNonvanishing_at_image
    (hO : iSup O = ⊤) (h : ActualPositivePowerCover O (u O F) (f B K p))
    (x : ↥(pullback p (Spec.algebraMap B K))) :
    ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O (u O F) d),
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O (u O F) s) ∧
        f B K p x ∈ actualZariskiLinePowerSections_nonvanishing O (u O F) s := by
  obtain ⟨d, hd, s, hA, hx⟩ := h x
  obtain ⟨t, ht⟩ := actualRankOnePowerSections_isLocalization_nonvanishing_preimage B⁰
    (IsPullback.of_hasPullback p (Spec.algebraMap B K)) O F hO s
  let W := actualZariskiLinePowerSections_nonvanishing O (u O F) t
  have ha : IsAffineOpen (f B K p ⁻¹ᵁ W) := ht.symm ▸ hA
  have hW : f B K p x ∈ W := show x ∈ f B K p ⁻¹ᵁ W from ht.symm ▸ hx
  obtain ⟨a, hne, ha'⟩ := exists_actualAffineOpen_over_principalOpen W B K p ha
  let r := Spec.algebraMap B (Localization.Away a)
  let g := pullback.fst p r
  have hr : r.opensRange = PrimeSpectrum.basicOpen a :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of B) a
  have hg : f B K p x ∈ g.opensRange := by
    change f B K p x ∈ (pullback.fst p r).opensRange
    rw [Scheme.Hom.opensRange_pullbackFst, hr]
    exact actualGenericProjection_mem_basicOpen B K p a hne x
  obtain ⟨y, hy⟩ := hg
  let b := actualZariskiLinePowerSections_pullback O (u O F) g d t
  have hb : actualZariskiLinePowerSections_nonvanishing _ _ b = g ⁻¹ᵁ W :=
    actualZariskiLinePowerSections_nonvanishing_pullback O (u O F) g t
  have hb' : y ∈ actualZariskiLinePowerSections_nonvanishing _ _ b := by
    rw [hb]
    change g y ∈ W
    rwa [hy]
  obtain ⟨c, hc, hc'⟩ := actualRankOnePowerSections_localization_affineNonvanishing a
    (IsPullback.of_hasPullback p r) O F hO b (hb.symm ▸ ha') y hb'
  exact ⟨d, hd, c, hc, hy ▸ hc'⟩

set_option maxHeartbeats 1400000 in
-- A single proper image of the complement handles all powers simultaneously.
/-- Positive affine nonvanishing coverage spreads to one principal open
of the original integral base, for the actual transitions of any rank-one frames. -/
theorem exists_actualRankOnePositivePowerCover_over_principalOpen
    (hO : iSup O = ⊤) (h : ActualPositivePowerCover O (u O F) (f B K p)) :
    ∃ a : B, a ≠ 0 ∧ ActualPositivePowerCover O (u O F)
      (pullback.fst p (Spec.algebraMap B (Localization.Away a))) := by
  let J := {t : Σ d : ℕ, actualZariskiLinePowerSections O (u O F) d //
    0 < t.1 ∧ IsAffineOpen (actualZariskiLinePowerSections_nonvanishing _ _ t.2)}
  let V (j : J) := actualZariskiLinePowerSections_nonvanishing O (u O F) j.val.2
  have hw (x : ↥(pullback p (Spec.algebraMap B K))) : f B K p x ∈ iSup V := by
    obtain ⟨d, hd, s, hs, hx⟩ := actualRankOneGeneric_affineNonvanishing_at_image B K p O F hO h x
    exact Opens.mem_iSup.mpr ⟨⟨⟨d, s⟩, hd, hs⟩, hx⟩
  obtain ⟨a, ha, hV⟩ := exists_actualPrincipalOpen_inside_genericNeighbourhood B K p (iSup V) hw
  refine ⟨a, ha, ?_⟩
  let r := Spec.algebraMap B (Localization.Away a)
  let g := pullback.fst p r
  let _ : IsAffineHom r := inferInstanceAs
    (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away a)))))
  let _ : IsAffineHom g := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback p r).flip (inferInstanceAs (IsAffineHom r))
  intro y
  have hr : r.opensRange = PrimeSpectrum.basicOpen a :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of B) a
  have hy : g y ∈ p ⁻¹ᵁ (PrimeSpectrum.basicOpen a) := by
    rw [← hr, ← Scheme.Hom.opensRange_pullbackFst]
    exact ⟨y, rfl⟩
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hV hy)
  refine ⟨j.val.1, j.property.1,
    actualZariskiLinePowerSections_pullback O (u O F) g j.val.1 j.val.2, ?_⟩
  rw [actualZariskiLinePowerSections_nonvanishing_pullback O (u O F) g j.val.2]
  exact ⟨j.property.2.preimage g, hj⟩

end WP.AlgebraicGeometry.MarkedCurves
