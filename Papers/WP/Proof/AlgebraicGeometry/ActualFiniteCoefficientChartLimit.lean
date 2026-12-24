import Papers.WP.Proof.AlgebraicGeometry.FiniteCoefficientAffineLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedAffineTransitionLimit

/-! The literal base change of a finite-coefficient chart is the limit
of its charts over all refinements of that original coefficient stage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K R : Type) [Field K] [CommRing R] [Algebra K R] (s : Finset R)

private abbrev D := (affineFiniteCoefficientRingDiagram K R).op ⋙ Scheme.Spec
private abbrev U := Over.forget (op s) ⋙ D K R
private abbrev C := (affineFiniteCoefficientSchemeCone K R).whisker (Over.forget (op s))
private abbrev Q := (affineFiniteCoefficientSchemeCone K R).π.app (op s)

private def finiteCoefficientStageProjection : U K R s ⟶
    (Functor.const (Over (op s))).obj ((D K R).obj (op s)) where
  app j := (D K R).map j.hom
  naturality := by
    intro i j f
    change (D K R).map f.left ≫ (D K R).map j.hom = (D K R).map i.hom ≫ 𝟙 _
    rw [← Functor.map_comp, Over.w, Category.comp_id]

private theorem finiteCoefficientStageProjection_cover (j : Over (op s)) :
    (C K R s).π.app j ≫ (finiteCoefficientStageProjection K R s).app j = Q K R s :=
  (affineFiniteCoefficientSchemeCone K R).w j.hom

variable {A : Scheme.{0}} (p : A ⟶ (D K R).obj (op s))

/-- The finite-stage chart as a diagram over the larger literal coefficient rings. -/
abbrev actualFiniteCoefficientChartDiagram :=
  actualBaseChangedAffineTransitionDiagram (U K R s) (finiteCoefficientStageProjection K R s) p

/-- The augmented cone is the original actual scalar extension of that chart. -/
abbrev actualFiniteCoefficientChartCone :=
  actualBaseChangedAffineTransitionCone (U K R s) (finiteCoefficientStageProjection K R s) p
    (C K R s) (Q K R s) (finiteCoefficientStageProjection_cover K R s)

instance {j j' : Over (op s)} (u : j ⟶ j') :
    IsAffineHom ((actualFiniteCoefficientChartDiagram K R s p).map u) := by
  let : IsAffineHom ((U K R s).map u) := by
    change IsAffineHom (Spec.map ((affineFiniteCoefficientRingDiagram K R).map u.left.unop))
    infer_instance
  infer_instance

/-- The original affine base change of each descended chart is the
affine-transition limit of its later-stage scalar extensions. -/
def actualFiniteCoefficientChartCone_isLimit :
    IsLimit (actualFiniteCoefficientChartCone K R s p) := by
  classical
  let h : IsLimit (C K R s) := ((Functor.Initial.isLimitWhiskerEquiv
    (Over.forget (op s)) (affineFiniteCoefficientSchemeCone K R)).symm)
      (affineFiniteCoefficientSchemeCone_isLimit K R)
  exact actualBaseChangedAffineTransitionCone_isLimit (U K R s)
    (finiteCoefficientStageProjection K R s) p (C K R s) (Q K R s)
    (finiteCoefficientStageProjection_cover K R s) h

end WP.AlgebraicGeometry.MarkedCurves
