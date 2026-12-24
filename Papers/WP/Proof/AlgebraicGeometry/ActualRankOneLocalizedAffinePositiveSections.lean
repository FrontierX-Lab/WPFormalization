import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePowerSectionsLocalization

/-! Actual affine nonvanishing opens on principal opens of the base
extend to actual affine nonvanishing opens of the original curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X Y : Scheme.{0}} {M : X.Modules} {ι : Type}
  (r : R) {q : X ⟶ Spec (CommRingCat.of R)}
  {p : Y ⟶ Spec (CommRingCat.of (Localization.Away r))} {g : Y ⟶ X}
  (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))))
  (O : ι → X.Opens) (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
  [QuasiCompact q] [IsSeparated q]

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev P (i : ι) := g ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O (u O F) g

include H

omit [QuasiCompact q] [IsSeparated q] in
private theorem localizedProjection_openImmersion : IsOpenImmersion g :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) H.flip inferInstance

omit [QuasiCompact q] [IsSeparated q] in
/-- The principal-base localization of the original total scheme is
exactly the nonvanishing locus of the original base scalar on it. -/
theorem actualRankOnePowerSections_localization_opensRange [IsOpenImmersion g] :
    g.opensRange = X.basicOpen (affineGroundConstantsTop q r) := by
  let K := Localization.Away r
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H.flip
    (⊤ : (Spec (CommRingCat.of K)).Opens)
  simp only [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange] at h
  let a := (Scheme.ΓSpecIso (CommRingCat.of R)).inv r
  have h₁ : (Spec (CommRingCat.of R)).basicOpen a = PrimeSpectrum.basicOpen r :=
    basicOpen_eq_of_affine (R := CommRingCat.of R) r
  have h₂ : q ⁻¹ᵁ (Spec (CommRingCat.of R)).basicOpen a =
      X.basicOpen (affineGroundConstantsTop q r) := Scheme.preimage_basicOpen q a
  have h₃ := Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of R) r
  exact h.trans ((congrArg (q ⁻¹ᵁ ·) (h₃.trans h₁.symm)).trans h₂)

set_option maxHeartbeats 850000 in
-- A chosen actual homogeneous section is compared before taking its open immersion image.
/-- A nonvanishing open of an actual section over a principal base open
has an open image that is the nonvanishing locus of an actual global powered section. -/
theorem actualRankOnePowerSections_localization_nonvanishing_image [IsOpenImmersion g]
    (hO : iSup O = ⊤) {d : ℕ}
    (s : actualZariskiLinePowerSections (P (g := g) O) (v (g := g) O F) d) :
    ∃ a : actualZariskiLinePowerSections O (u O F) d,
      actualZariskiLinePowerSections_nonvanishing O (u O F) a =
        g ''ᵁ actualZariskiLinePowerSections_nonvanishing (P (g := g) O) (v (g := g) O F) s := by
  obtain ⟨a, ha⟩ := actualRankOnePowerSections_isLocalization_nonvanishing_preimage
    (Submonoid.powers r) H O F hO s
  refine ⟨(affineGroundConstantsTop q r) • a, ?_⟩
  rw [actualZariskiLinePowerSections_nonvanishing_smul, ← ha, g.image_preimage_eq_opensRange_inf,
    actualRankOnePowerSections_localization_opensRange r H]

/-- A single affine positive chart after principal base localization
supplies an actual affine positive chart on the original total scheme. -/
theorem actualRankOnePowerSections_localization_affineNonvanishing
    (hO : iSup O = ⊤) {d : ℕ}
    (s : actualZariskiLinePowerSections (P (g := g) O) (v (g := g) O F) d)
    (hA : IsAffineOpen
      (actualZariskiLinePowerSections_nonvanishing (P (g := g) O) (v (g := g) O F) s))
    (y : Y) (hy : y ∈
      actualZariskiLinePowerSections_nonvanishing (P (g := g) O) (v (g := g) O F) s) :
    ∃ a : actualZariskiLinePowerSections O (u O F) d,
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O (u O F) a) ∧
        g y ∈ actualZariskiLinePowerSections_nonvanishing O (u O F) a := by
  let := localizedProjection_openImmersion r H
  obtain ⟨a, ha⟩ := actualRankOnePowerSections_localization_nonvanishing_image r H O F hO s
  refine ⟨a, ?_⟩
  rw [ha]
  exact ⟨hA.image_of_isOpenImmersion g, ⟨y, hy, rfl⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
