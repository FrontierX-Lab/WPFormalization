import Papers.WP.Proof.AlgebraicGeometry.ProjectiveLineLaurentSectionSplitting
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange
import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections

/-! The actual curve-chart morphism reads the coordinate of the reciprocal pencil. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite
open WP.Geometry.GroundSections WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem appLE_eq {X Y : Scheme.{0}} {f g : X ⟶ Y} (e : f = g) (U : Y.Opens)
    (h : ⊤ ≤ f ⁻¹ᵁ U) (k : ⊤ ≤ g ⁻¹ᵁ U) :
    f.appLE U ⊤ h = g.appLE U ⊤ k := by subst g; rfl

private theorem chartInclusion {X : Scheme.{0}} (U : X.Opens) :
    U.ι.appLE U ⊤ (fun x _ => x.property) = U.topIso.inv := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  rfl

private theorem appTopOfLE {X Y : Scheme.{0}} (f : X ⟶ Y) :
    f.appLE ⊤ ⊤ (by simp) = f.appTop := by
  change f.appTop ≫ X.presheaf.map (𝟙 (op ⊤)) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

variable {X Y : Scheme.{0}} {D : Type} [CommRing D]
    (f : X ⟶ Y) (j : Spec (CommRingCat.of D) ⟶ Y) [IsOpenImmersion j]
    (U : X.Opens) (hU : U ≤ f ⁻¹ᵁ j.opensRange)

private theorem compareChart (e : U.toScheme ⟶ Spec (CommRingCat.of D)) (h : U.ι ≫ f = e ≫ j) :
    f.appLE j.opensRange U hU ≫ U.topIso.inv =
      (IsOpenImmersion.ΓIsoTop j).inv ≫ e.appTop := by
  rw [← chartInclusion U, imageSections_inv, ← appTopOfLE e, Scheme.Hom.appLE_comp_appLE,
    Scheme.Hom.appLE_comp_appLE]
  exact appLE_eq h j.opensRange _ _

/-- On the actual chart, the affine coordinate map is the section map
of the supplied original factorization of the chart arrow. -/
theorem actualPencilChartArrow_appLE (e : U.toScheme ⟶ Spec (CommRingCat.of D))
    (h : U.ι ≫ f = e ≫ j) :
    (affineImageSectionsIso j).inv ≫ f.appLE j.opensRange U hU ≫ U.topIso.inv =
      (Scheme.ΓSpecIso (CommRingCat.of D)).inv ≫ e.appTop := by
  simp only [affineImageSectionsIso, Iso.trans_inv, Iso.symm_inv, Category.assoc,
    compareChart f j U hU e h, Iso.hom_inv_id_assoc]

private theorem constantsChart {R : Type} [CommRing R] (q : X ⟶ Spec (CommRingCat.of R)) :
    affineGroundConstants q U ≫ U.topIso.inv = constants (U.ι ≫ q) := by
  unfold affineGroundConstants constants
  rw [Category.assoc, ← chartInclusion U, Scheme.Hom.appLE_comp_appLE, appTopOfLE]

/-- When the actual affine arrow is defined by one section, the full polynomial
coefficient map is evaluation at that section over the original ground. -/
theorem actualPencilChartArrow_polynomial {R : Type} [CommRing R]
    (q : X ⟶ Spec (CommRingCat.of R)) (i : Spec (CommRingCat.of (Polynomial R)) ⟶ Y)
    [IsOpenImmersion i] (hV : U ≤ f ⁻¹ᵁ i.opensRange) (x : Γ(X, U))
    (e : U.ι ≫ f = sectionMorphism (U.ι ≫ q) (U.topIso.inv x) ≫ i) :
    (f.appLE i.opensRange U hV).hom.comp (affineImageSectionsIso i).inv.hom =
      Polynomial.eval₂RingHom (affineGroundConstants q U).hom x := by
  apply RingHom.ext
  intro a
  apply (U.topIso.commRingCatIsoToRingEquiv.symm).injective
  have hc := actualPencilChartArrow_appLE f i U hV _ e
  rw [sectionMorphism_coordinates] at hc
  have h₀ := ConcreteCategory.congr_hom hc a
  have h₁ (r : R) : U.topIso.inv (affineGroundConstants q U r) = constants (U.ι ≫ q) r :=
    ConcreteCategory.congr_hom (constantsChart U q) r
  have h₂ : U.topIso.inv.hom.comp (affineGroundConstants q U).hom =
      (constants (U.ι ≫ q)).hom := RingHom.ext h₁
  change U.topIso.inv (f.appLE i.opensRange U hV ((affineImageSectionsIso i).inv a)) =
    U.topIso.inv (Polynomial.eval₂ (affineGroundConstants q U).hom x a)
  change U.topIso.inv (f.appLE i.opensRange U hV ((affineImageSectionsIso i).inv a)) =
    Polynomial.eval₂ (constants (U.ι ≫ q)).hom (U.topIso.inv x) a at h₀
  rw [h₀, Polynomial.hom_eval₂, h₂]

end WP.AlgebraicGeometry.MarkedCurves
