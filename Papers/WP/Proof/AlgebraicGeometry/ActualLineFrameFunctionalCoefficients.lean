import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealFrameBaseChange

/-! Actual functional coefficients in unit frames, with their exact
relative module pullback and frame-change formulas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.BaseChange
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Canonical inverse-image map on an actual unit-valued functional. -/
def pullUnitFunctional {X Y : Scheme.{0}} (f : Y ⟶ X) {M : X.Modules}
    (a : M ⟶ unit X) : (Scheme.Modules.pullback f).obj M ⟶ unit Y :=
  (Scheme.Modules.pullback f).map a ≫ (unitPullbackIso f).hom

@[reassoc]
theorem pullUnitFunctional_comp {X Y Z : Scheme.{0}} (u : Y ⟶ X) (v : Z ⟶ Y)
    {M : X.Modules} (a : M ⟶ unit X) :
    (Scheme.Modules.pullbackComp v u).hom.app M ≫ pullUnitFunctional (v ≫ u) a =
      pullUnitFunctional v (pullUnitFunctional u a) := by
  let P := Scheme.Modules.pullback v
  let Q := Scheme.Modules.pullback u
  let C := Scheme.Modules.pullbackComp v u
  have hc := pullbackUnit_comp v u
  change C.inv.app (unit X) ≫ P.map (unitPullbackIso u).hom ≫ (unitPullbackIso v).hom =
    (unitPullbackIso (v ≫ u)).hom at hc
  have hu : C.hom.app (unit X) ≫ (unitPullbackIso (v ≫ u)).hom =
      P.map (unitPullbackIso u).hom ≫ (unitPullbackIso v).hom := by
    rw [← hc, C.hom_inv_id_app_assoc]
  have hn := C.hom.naturality a
  change P.map (Q.map a) ≫ C.hom.app (unit X) =
    C.hom.app M ≫ (Scheme.Modules.pullback (v ≫ u)).map a at hn
  change C.hom.app M ≫ (Scheme.Modules.pullback (v ≫ u)).map a ≫
    (unitPullbackIso (v ≫ u)).hom = P.map (Q.map a ≫ (unitPullbackIso u).hom) ≫
      (unitPullbackIso v).hom
  rw [← Category.assoc, ← hn, Category.assoc, hu, Functor.map_comp, Category.assoc]

/-- Pull a genuine unit frame through the original module pullback. -/
def transportedUnitFrame {X Y Z : Scheme.{0}} (u : Y ⟶ X) (v : Z ⟶ Y)
    (w : Z ⟶ X) (h : v ≫ u = w) {M : X.Modules}
    (a : unit Y ≅ (Scheme.Modules.pullback u).obj M) :
    unit Z ≅ (Scheme.Modules.pullback w).obj M :=
  (unitPullbackIso v).symm ≪≫ (Scheme.Modules.pullback v).mapIso a ≪≫
    (Scheme.Modules.pullbackComp v u).app M ≪≫ (Scheme.Modules.pullbackCongr h).app M

/-- The coefficient of the same functional in a pulled frame is the
actual pullback of its original coordinate. -/
theorem transportedUnitFrame_coefficient
    {X Y Z : Scheme.{0}} (u : Y ⟶ X) (v : Z ⟶ Y) (w : Z ⟶ X) (h : v ≫ u = w)
    {M : X.Modules} (a : unit Y ≅ (Scheme.Modules.pullback u).obj M)
    (r : M ⟶ unit X) :
    unitCoefficient ((transportedUnitFrame u v w h a).hom ≫ pullUnitFunctional w r) =
      v.appTop (unitCoefficient (a.hom ≫ pullUnitFunctional u r)) := by
  subst w
  have hRefl : ((Scheme.Modules.pullbackCongr (rfl : v ≫ u = v ≫ u)).app M).hom = 𝟙 _ := rfl
  simp only [transportedUnitFrame, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc, hRefl, Category.id_comp]
  change unitCoefficient ((unitPullbackIso v).inv ≫
    (Scheme.Modules.pullback v).map a.hom ≫ (Scheme.Modules.pullbackComp v u).hom.app M ≫
      pullUnitFunctional (v ≫ u) r) = _
  rw [pullUnitFunctional_comp, pullUnitFunctional, ← Functor.map_comp_assoc,
    unitCoefficient_pullback]

/-- Coefficients of both functionals transform by the same unit, so
their two products agree in any pair of true frames. -/
theorem lineFunctional_coefficients_cross {X : Scheme.{0}} {M : X.Modules}
    (a b : unit X ≅ M) (f g : M ⟶ unit X) :
    unitCoefficient (a.hom ≫ f) * unitCoefficient (b.hom ≫ g) =
      unitCoefficient (a.hom ≫ g) * unitCoefficient (b.hom ≫ f) := by
  have hf : b.hom ≫ f = (b.hom ≫ a.inv) ≫ (a.hom ≫ f) := by
    rw [Category.assoc, Iso.inv_hom_id_assoc]
  have hg : b.hom ≫ g = (b.hom ≫ a.inv) ≫ (a.hom ≫ g) := by
    rw [Category.assoc, Iso.inv_hom_id_assoc]
  rw [hf,hg,unitCoefficient_comp,unitCoefficient_comp]
  ring

end WP.AlgebraicGeometry.MarkedCurves
