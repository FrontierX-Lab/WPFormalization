import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange

/-! Restrictions of actual ground structure sheaves on a fixed original scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [CommRing K] {X Y W : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of K))

private abbrev Sections (p : Y ⟶ Spec (CommRingCat.of K)) (U : Y.Opens) :=
  (affineGroundStructureModuleSheaf p).obj.obj (op U)

private def groundAppLE (p : Y ⟶ Spec (CommRingCat.of K)) (r : W ⟶ Spec (CommRingCat.of K))
    (a : W ⟶ Y) (ha : a ≫ p = r) (U : Y.Opens) (V : W.Opens) (hV : V ≤ a ⁻¹ᵁ U) :
    Sections p U →ₗ[K] Sections r V where
  __ := (a.appLE U V hV).hom.toAddMonoidHom
  map_smul' c s := by
    have hConst : affineGroundConstants p U ≫ a.appLE U V hV = affineGroundConstants r V := by
      simp only [affineGroundConstants, Category.assoc, Scheme.Hom.appLE_comp_appLE, ha]
    let t : Γ(Y, U) := s
    change (a.appLE U V hV) ((affineGroundConstants p U) c * t) =
      (affineGroundConstants r V) c * (a.appLE U V hV) t
    rw [map_mul]
    exact congrArg (· * (a.appLE U V hV) t) (ConcreteCategory.congr_hom hConst c)

/-- The genuine ground-linear structure sheaf pushed along its actual map into `X`. -/
abbrev actualGroundStructurePushforward (f : Y ⟶ X) :=
  (TopCat.Sheaf.pushforward (ModuleCat K) f.base).obj (affineGroundStructureModuleSheaf (f ≫ q))

/-- The original structural restriction to the pushforward of an actual scheme over `X`. -/
def actualGroundStructurePushforwardUnit (f : Y ⟶ X) :
    affineGroundStructureModuleSheaf q ⟶ actualGroundStructurePushforward q f where
  hom := {
    app U := ConcreteCategory.ofHom (C := ModuleCat K)
      (groundAppLE q (f ≫ q) f rfl U.unop _ le_rfl)
    naturality := by
      intro U V e
      apply ConcreteCategory.hom_ext
      intro s
      have h : X.presheaf.map e ≫ f.appLE V.unop (f ⁻¹ᵁ V.unop) le_rfl =
          f.appLE U.unop (f ⁻¹ᵁ U.unop) le_rfl ≫
            Y.presheaf.map ((Opens.map f.base).map e.unop).op := by
        rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
      exact ConcreteCategory.congr_hom h s }

/-- The structure restriction between two genuine maps into the same original scheme. -/
def actualGroundStructurePushforwardMap (f : Y ⟶ X) (g : W ⟶ X) (a : W ⟶ Y) (h : a ≫ f = g) :
    actualGroundStructurePushforward q f ⟶ actualGroundStructurePushforward q g where
  hom := {
    app U := ConcreteCategory.ofHom (C := ModuleCat K)
      (groundAppLE (f ≫ q) (g ≫ q) a (by rw [← Category.assoc, h])
        (f ⁻¹ᵁ U.unop) (g ⁻¹ᵁ U.unop) (by rw [← Scheme.Hom.comp_preimage, h]))
    naturality := by
      intro U V e
      apply ConcreteCategory.hom_ext
      intro s
      have hU : g ⁻¹ᵁ U.unop ≤ a ⁻¹ᵁ (f ⁻¹ᵁ U.unop) := by rw [← Scheme.Hom.comp_preimage, h]
      have hV : g ⁻¹ᵁ V.unop ≤ a ⁻¹ᵁ (f ⁻¹ᵁ V.unop) := by rw [← Scheme.Hom.comp_preimage, h]
      have cmp : Y.presheaf.map ((Opens.map f.base).map e.unop).op ≫
          a.appLE (f ⁻¹ᵁ V.unop) (g ⁻¹ᵁ V.unop) hV =
          a.appLE (f ⁻¹ᵁ U.unop) (g ⁻¹ᵁ U.unop) hU ≫
            W.presheaf.map ((Opens.map g.base).map e.unop).op := by
        rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
      exact ConcreteCategory.congr_hom cmp s }

@[simp] theorem actualGroundStructurePushforwardUnit_app (f : Y ⟶ X) (U : X.Opens)
    (s : Sections q U) :
    (actualGroundStructurePushforwardUnit q f).hom.app (op U) s = f.app U s := by
  change f.appLE U (f ⁻¹ᵁ U) le_rfl s = _
  rw [Scheme.Hom.appLE_eq_app]

@[simp] theorem actualGroundStructurePushforwardMap_app (f : Y ⟶ X) (g : W ⟶ X)
    (a : W ⟶ Y) (h : a ≫ f = g) (U : X.Opens) (s : Sections (f ≫ q) (f ⁻¹ᵁ U)) :
    (actualGroundStructurePushforwardMap q f g a h).hom.app (op U) s =
      a.appLE (f ⁻¹ᵁ U) (g ⁻¹ᵁ U) (by rw [← Scheme.Hom.comp_preimage, h]) s := rfl

end WP.AlgebraicGeometry.MarkedCurves
