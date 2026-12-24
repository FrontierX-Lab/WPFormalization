import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingFunctor
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetConormalBefore

/-! Every retained cotangent line on the separating divisor comes from its component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

open Contract
variable {S T U : Scheme.{0}} {g h m n : ℕ}
    {A : StableMarkedCurveFamily S g (m + 1)} {B : StableMarkedCurveFamily S h (n + 1)}
    {C : StableMarkedCurveFamily T g (m + 1)} {D : StableMarkedCurveFamily T h (n + 1)}

variable (J : Join A B) (K : Join C D) {f : S ⟶ T}
    (u : Cartesian f A C) (v : Cartesian f B D)
    [IsAffine S] [IsReduced S] [IsLocallyNoetherian S]

open ComplexEtale ComplexEtale.Forget

local notation "P" => Scheme.Modules.pullback

def Cartesian.pullLine {X : StableMarkedCurveFamily S g n}
    {Y : StableMarkedCurveFamily T g n} (u : Cartesian f X Y) (t : Fin n) :
    (P f).obj (markedCotangent Y t) ⟶ markedCotangent X t :=
  conormalMap (Y.prestable.marks t) (X.prestable.marks t) u.total f (u.marks t)

variable [IsAffine T] [IsReduced T] [IsLocallyNoetherian T]

def Join.leftIso (t : Fin m) :
    markedCotangent J.family (t.castAdd n) ≅ markedCotangent A t.castSucc := by
  let _ := chart_reduced J.family
  let _ := J.iso_left t
  exact ((Scheme.Modules.pullbackId S).app
    (conormal (J.family.prestable.marks (t.castAdd n)))).symm ≪≫
    asIso (conormalMap _ _ J.i (𝟙 _) ((J.left t).trans (Category.id_comp _).symm))

def Join.rightIso (t : Fin n) :
    markedCotangent J.family (t.natAdd m) ≅ markedCotangent B t.castSucc := by
  let _ := chart_reduced J.family
  let _ := J.iso_right t
  exact ((Scheme.Modules.pullbackId S).app
    (conormal (J.family.prestable.marks (t.natAdd m)))).symm ≪≫
    asIso (conormalMap _ _ J.j (𝟙 _) ((J.right t).trans (Category.id_comp _).symm))

theorem Join.left_natural (t : Fin m) :
    (J.map K u v).pullLine (t.castAdd n) ≫ (J.leftIso t).hom =
      (P f).map (K.leftIso t).hom ≫ u.pullLine t.castSucc := by
  simp only [Join.leftIso,Cartesian.pullLine,Iso.trans_hom,Iso.symm_hom,Iso.app_inv,
    asIso_hom,Functor.map_comp,Category.assoc (obj := S.Modules)]
  rw [conormal_post, Fibre.Vertical.before, Derivative.align (J.map_i K u v)]

theorem Join.right_natural (t : Fin n) :
    (J.map K u v).pullLine (t.natAdd m) ≫ (J.rightIso t).hom =
      (P f).map (K.rightIso t).hom ≫ v.pullLine t.castSucc := by
  simp only [Join.rightIso,Cartesian.pullLine,Iso.trans_hom,Iso.symm_hom,Iso.app_inv,
    asIso_hom,Functor.map_comp,Category.assoc (obj := S.Modules)]
  rw [conormal_post, Fibre.Vertical.before, Derivative.align (J.map_j K u v)]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
