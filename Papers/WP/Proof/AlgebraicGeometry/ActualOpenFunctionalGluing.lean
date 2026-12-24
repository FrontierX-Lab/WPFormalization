import Papers.WP.Proof.AlgebraicGeometry.ActualLineFrameFunctionalCoefficients
import Papers.WP.Proof.Geometry.OriginalExtAmbientTwist

/-! Unit-valued module maps on a chart are sections of the actual Hom sheaf over its open image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Gluing
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.BaseChange

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f] (M : X.Modules)

/-- The actual open Hom section and the module functional after chart pullback agree. -/
def openImageUnitFunctionalEquiv :
    HomSection X M (unit X) (f ''ᵁ ⊤) ≃ ((Scheme.Modules.pullback f).obj M ⟶ unit Y) :=
  (Restriction.componentEquiv f M (unit X) ⊤).toEquiv.trans <|
    (globalHomEquiv Y (M.restrict f) ((unit X).restrict f)).trans <|
      ((Scheme.Modules.restrictFunctorIsoPullback f).app M).homCongr
        (Scheme.Modules.restrictUnitIso f)

private theorem globalHomEquiv_forward_over (g : M ⟶ unit X) :
    globalHomEquiv Y (M.restrict f) ((unit X).restrict f)
        (Restriction.forward f M (unit X) ⊤ (g.over (f ''ᵁ ⊤))) =
      (Scheme.Modules.restrictFunctor f).map g := by
  ext V x
  rfl

/-- The identification sends restriction of a global functional to its ordinary pullback. -/
theorem openImageUnitFunctionalEquiv_over (g : M ⟶ unit X) :
    openImageUnitFunctionalEquiv f M (g.over (f ''ᵁ ⊤)) = pullUnitFunctional f g := by
  change ((Scheme.Modules.restrictFunctorIsoPullback f).app M).inv ≫
    globalHomEquiv Y (M.restrict f) ((unit X).restrict f)
      (Restriction.forward f M (unit X) ⊤ (g.over (f ''ᵁ ⊤))) ≫
      (Scheme.Modules.restrictUnitIso f).hom = _
  rw [globalHomEquiv_forward_over, ← restrictUnit_pullbackUnit f,
    ← Category.assoc ((Scheme.Modules.restrictFunctor f).map g),
    (Scheme.Modules.restrictFunctorIsoPullback f).hom.naturality,
    Category.assoc ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app M)]
  change ((Scheme.Modules.restrictFunctorIsoPullback f).app M).inv ≫
      ((Scheme.Modules.restrictFunctorIsoPullback f).app M).hom ≫ _ = _
  rw [Iso.inv_hom_id_assoc]
  rfl

private theorem globalHomEquiv_smul {A B : Y.Modules} (r : Γ(Y, ⊤))
    (s : HomSection Y A B ⊤) :
    globalHomEquiv Y A B (r • s) = globalHomEquiv Y A B s ≫ scalarEnd Y B r := by
  ext V x
  rfl

private theorem unitCoefficient_scalarEnd (z : Γ(Y, ⊤)) :
    unitCoefficient (scalarEnd Y (unit Y) z) = z := by
  change Y.presheaf.map (homOfLE (show (⊤ : Y.Opens) ≤ ⊤ from le_rfl)).op z * 1 = z
  simp

/-- Frame coefficients intertwine the actual structure map on the open immersion. -/
theorem openImageUnitFunctional_coefficient_smul
    (a : unit Y ≅ (Scheme.Modules.pullback f).obj M) (r : Γ(X, f ''ᵁ ⊤))
    (s : HomSection X M (unit X) (f ''ᵁ ⊤)) :
    unitCoefficient (a.hom ≫ openImageUnitFunctionalEquiv f M (r • s)) =
      (f.appIso ⊤).hom r * unitCoefficient (a.hom ≫ openImageUnitFunctionalEquiv f M s) := by
  change unitCoefficient (a.hom ≫ ((Scheme.Modules.restrictFunctorIsoPullback f).app M).inv ≫
    globalHomEquiv Y (M.restrict f) ((unit X).restrict f)
      (Restriction.forward f M (unit X) ⊤ (r • s)) ≫
    (Scheme.Modules.restrictUnitIso f).hom) = _
  rw [Restriction.forward_smul, globalHomEquiv_smul, Category.assoc,
    scalarEnd_naturality Y (Scheme.Modules.restrictUnitIso f).hom]
  simp only [← Category.assoc, unitCoefficient_comp, unitCoefficient_scalarEnd]
  change _ * (f.appIso ⊤).hom r = (f.appIso ⊤).hom r * _
  exact mul_comm _ _

/-- A genuine Hom section on an open chart is determined by, and can be
constructed from, its coefficient in a chosen unit frame. -/
theorem existsUnique_openImageUnitFunctional_coefficient
    (a : unit Y ≅ (Scheme.Modules.pullback f).obj M) (r : Γ(Y, ⊤)) :
    ∃! s : HomSection X M (unit X) (f ''ᵁ ⊤),
      unitCoefficient (a.hom ≫ openImageUnitFunctionalEquiv f M s) = r := by
  let E := openImageUnitFunctionalEquiv f M
  let s := E.symm (a.inv ≫ scalarEnd Y (unit Y) r)
  refine ⟨s,?_,?_⟩
  · change unitCoefficient (a.hom ≫ E (E.symm _)) = r
    rw [Equiv.apply_symm_apply, Iso.hom_inv_id_assoc, unitCoefficient_scalarEnd]
  · intro z hz
    apply E.injective
    apply (cancel_epi a.hom).mp
    change a.hom ≫ E z = a.hom ≫ E (E.symm _)
    rw [Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]
    have h : unitCoefficient (a.hom ≫ E z) =
        unitCoefficient (scalarEnd Y (unit Y) r) := hz.trans (unitCoefficient_scalarEnd r).symm
    ext V x
    rw [unitMapValue, unitMapValue, h]

/-- A section restriction from a chart to an actual subchart reads as the
original global pullback on the chart rings. -/
theorem openImage_appIso_restrict {Z : Scheme.{0}} (v : Z ⟶ Y) [IsOpenImmersion v]
    (h : (v ≫ f) ''ᵁ ⊤ ≤ f ''ᵁ ⊤) :
    X.presheaf.map (homOfLE h).op ≫ ((v ≫ f).appIso ⊤).hom =
      (f.appIso ⊤).hom ≫ v.appTop := by
  have hTop : v.appTop = v.appLE ⊤ ⊤ le_top := by
    change v.appTop = v.appTop ≫ Z.presheaf.map (𝟙 (op ⊤))
    rw [Z.presheaf.map_id, Category.comp_id]
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE,
    hTop, Scheme.Hom.appLE_comp_appLE]


end WP.AlgebraicGeometry.MarkedCurves
