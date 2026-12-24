import Papers.WP.Proof.AlgebraicGeometry.AffineOpenSchemeGluing
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! The projections of an actual affine-open diagram remain Cartesian on its
literal glued scheme. Properness can be checked on these same charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace.Opens

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} [IsAffineHom (pullback.diagonal (terminal.from X))]

private abbrev J (X : Scheme.{0}) := X.affineOpens

variable (F : J X ⥤ Scheme.{0}) (p : F ⟶ (Functor.const (J X)).obj X)
  [∀ {i j : J X} (f : i ⟶ j), IsOpenImmersion (F.map f)]
  [(F ⋙ Scheme.forget).IsLocallyDirected]
  (hR : ∀ {i j : J X} (f : i ⟶ j), (F.map f).opensRange = (p.app j) ⁻¹ᵁ i.val)
  (q : ∀ i : J X, F.obj i ⟶ Spec Γ(X, i.val))
  (hq : ∀ i : J X, q i ≫ i.property.fromSpec = p.app i)

include hR hq in
/-- The exact affine chart is the Cartesian pullback of the global morphism
along the original affine open immersion. -/
theorem affineOpenGluedProjection_chart_isPullback (i : J X) :
    IsPullback (colimit.ι F i) (q i) (affineOpenGluedProjection F p) i.property.fromSpec := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback
  · rw [affineOpenGluedProjection_chart, hq]
  · rw [i.property.opensRange_fromSpec]
    exact affineOpenGluedProjection_opensRange F p hR i

private def literalAffineOpenCover (X : Scheme.{0}) : X.OpenCover :=
  Scheme.Cover.mkOfCovers (J X) (fun i => Spec Γ(X, i.val)) (fun i => i.property.fromSpec)
    (fun x => by
      have hx : x ∈ (⨆ i : J X, i.val) := by rw [iSup_affineOpens_eq_top X]; exact trivial
      obtain ⟨i, hi⟩ := mem_iSup.mp hx
      exact ⟨i, (show x ∈ Set.range i.property.fromSpec from by rwa [i.property.range_fromSpec])⟩)
    (fun _ => inferInstance)

include hR hq in
/-- A locally proper scheme diagram gives a proper morphism from its
actual affine-open gluing to the original base. -/
theorem affineOpenGluedProjection_isProper (hProper : ∀ i : J X, IsProper (q i)) :
    IsProper (affineOpenGluedProjection F p) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) (literalAffineOpenCover X)).mpr
  intro i
  change IsProper (pullback.snd (affineOpenGluedProjection F p) i.property.fromSpec)
  have H := affineOpenGluedProjection_chart_isPullback F p hR q hq i
  have hi := hProper i
  rwa [← H.isoPullback_hom_snd, MorphismProperty.cancel_left_of_respectsIso (P := @IsProper)] at hi

end WP.AlgebraicGeometry.MarkedCurves
