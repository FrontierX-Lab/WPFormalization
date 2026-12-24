import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalFiniteSubsystem
import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexPrincipalFiniteProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualSchematicImageProperOfFinitePencil

/-! Properness of the actual canonical contraction over a Noetherian affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra ℂ R] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (D : ActualStableCanonicalFiniteFramesArbitraryBase F)

private abbrev O (i : Fin D.size) : F.prestable.curve.Opens := (D.opens i).val
private abbrev q := F.prestable.projection
private abbrev u (i j : Fin D.size) : Γ(F.prestable.curve, O F D i ⊓ O F D j) :=
  actualOpenFrameTransition (O F D) D.frame i j
private abbrev W := actualZariskiLineSectionProj_generatedOpen (O F D) (u F D)
private abbrev a := actualAffineSectionProj_generatedMap (O F D) (u F D) (q F)
  (fun i j => (actualOpenFrameTransition (O F D) D.frame i j).isUnit)
private abbrev b := gradedProjToCoefficients (actualAffineSectionRing_grade (q F) (O F D) (u F D))

omit [IsNoetherianRing R] in
private theorem pencils (h : 2 < 2 * g) (z : Spec (CommRingCat.of R)) :
    ∃ r : R, r ∉ z.asIdeal ∧
      let v := Spec.algebraMap R (Localization.Away r)
      ∃ (ρ : Polynomial ℂ →+* Localization.Away r)
        (e : pullback (q F) v ⟶ Line ℂ (Localization.Away r) ρ),
        IsFinite e ∧ e ≫ toBase ℂ (Localization.Away r) ρ = pullback.snd (q F) v := by
  obtain ⟨r, hr, ρ, e, he, hv, _⟩ :=
    exists_actualStableComplexPrincipalFiniteProjection F (by omega) z
  exact ⟨r, hr, ρ, e, he, hv⟩

set_option maxRecDepth 5100 in
set_option maxHeartbeats 5400000 in
-- Use the same kernel ideal as the original generated-open comparison.
/-- The actual canonical image over every Noetherian affine complex base is proper
over its base. No finite generation hypothesis on the canonical ring is used. -/
theorem actualForgetOnlyMarkCanonicalAffine_proper (h : 2 < 2 * g) :
    IsProper ((a F D).imageι ≫ b F D) := by
  let _ : IsProper (q F) := F.prestable.proper
  have hO : iSup (O F D) = ⊤ := D.covers
  have hAff (i : Fin D.size) : IsAffineOpen (O F D i) := (D.opens i).property
  have hW : W F D = ⊤ :=
    actualForgetOnlyMarkCanonical_generatedOpen_eq_top F (O F D) D.frame hO hAff h
  let _ : IsIso (W F D).ι := by
    rw [hW, ← Scheme.topIso_hom]
    infer_instance
  let c := actualForgetOnlyMarkCanonical_globalComparison F (O F D) D.frame hO hAff h
  obtain ⟨hc, _, hover⟩ :=
    actualForgetOnlyMarkCanonical_globalComparison_properSurjective F (O F D) D.frame hO hAff h
  obtain ⟨P, p, v, hsep, hft, hv, hvb⟩ :=
    actualForgetOnlyMarkCanonical_exists_affineTarget F (O F D) D.frame hO hAff h
  let _ : IsProper c := hc
  let _ : IsSeparated (b F D) := by unfold b gradedProjToCoefficients; infer_instance
  let _ : IsSeparated p := hsep
  let _ : LocallyOfFiniteType p := hft
  let _ : IsAffineHom v := hv
  have hp := actualSchematicImage_proper_of_principalPencils (K := ℂ)
    (q F) c (b F D) hover p v hvb (pencils F h)
  have heq : c.ker = (a F D).ker :=
    Scheme.Hom.ker_comp_of_isIso (inv (W F D).ι) (a F D)
  change IsProper (c.ker.subschemeι ≫ b F D) at hp
  rw [heq] at hp
  exact hp

end WP.AlgebraicGeometry.MarkedCurves
