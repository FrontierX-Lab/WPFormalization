import Papers.WP.Proof.External.Classical.ActualMixedFlagFromTwoCurves

/-! Restricting an ambient inverse-line section along an actual scheme morphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

open WP.Geometry.ModuleHomSheaf.LineFrame

variable {L : W.Modules}

open WP.Geometry.ModuleHomSheaf.UnitPullback

variable {T : Scheme.{0}} (t : T ⟶ W) {U : W.Opens}

/-- Pull a dual section back using the canonical pullback of the structure module. -/
def pullInverseSection (s : L ⟶ unit W) : (Scheme.Modules.pullback t).obj L ⟶ unit T :=
  (Scheme.Modules.pullback t).map s ≫ (unitPullbackIso t).hom

/-- The local Hom-sheaf comparison applied to the restriction of a global arrow. -/
theorem localPullSection_over {M : W.Modules} (s : L ⟶ M) (U : W.Opens) :
    localPullSection t L M U (s.over U) =
      ((Scheme.Modules.pullback t).map s).over (t ⁻¹ᵁ U) := by
  have h := localPullSection_naturality t L L (𝟙 L) s U (𝟙 _)
  rw [CategoryTheory.Functor.map_id, localPullSection_id] at h
  change localPullSection t L M U (𝟙 _ ≫ 𝟙 _ ≫ s.over U) =
    𝟙 _ ≫ 𝟙 _ ≫ ((Scheme.Modules.pullback t).map s).over (t ⁻¹ᵁ U) at h
  simpa only [Category.id_comp] using h

/-- A section trivializing a chart also trivializes the inverse image chart. -/
theorem pullInverseSection_frame (s : L ⟶ unit W) (e : L.over U ≅ (unit W).over U)
    (hs : s.over U = e.hom) :
    (pullInverseSection t s).over (t ⁻¹ᵁ U) = (pulledFrame W L e t).hom := by
  change ((Scheme.Modules.pullback t).map s).over (t ⁻¹ᵁ U) ≫
    (unitPullbackIso t).hom.over (t ⁻¹ᵁ U) = localPullSection t L (unit W) U e.hom ≫ _
  rw [← hs, localPullSection_over]
  rfl

/-- A coefficient of the structure sheaf is mapped by the scheme map on sections. -/
theorem unitPullSection_value (r : HomSection W (unit W) (unit W) U) :
    unitSectionEquiv T (unit T) (t ⁻¹ᵁ U)
      (((unitPullbackIso t).inv.over (t ⁻¹ᵁ U) ≫ localPullSection t _ _ U r) ≫
        (unitPullbackIso t).hom.over (t ⁻¹ᵁ U)) =
    t.app U (unitSectionEquiv W (unit W) U r) := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction t
  have he : A.homEquiv _ _ (unitPullbackIso t).hom =
      SheafOfModules.unitToPushforwardObjUnit t.toRingCatSheafHom := Equiv.apply_symm_apply _ _
  let f := (unitPullbackIso t).inv.over (t ⁻¹ᵁ U) ≫ localPullSection t _ _ U r
  change Scheme.Modules.Hom.app (unitPullbackIso t).hom (t ⁻¹ᵁ U)
    (unitSectionEquiv T ((Scheme.Modules.pullback t).obj (unit W)) (t ⁻¹ᵁ U) f) = _
  unfold f
  rw [localPullSection_unit_value]
  exact (congrArg (fun a => Scheme.Modules.Hom.app a U (unitSectionEquiv W (unit W) U r))
    he).trans (unitCoefficient_app t U _)

end WP.NefFoundations
