import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailCollisionSplit

/-! Actual geometric objects of the forgetful fibre with a fixed identification of the old curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

structure Lift (hr : 2 < 2 * g + n) (F : StableMarkedCurveFamily k g n) where
  A : Family g (n + 1)
  affine : IsAffine A.base
  reduced : IsReduced A.base
  x : Point A.base
  base : x ≫ A.ground = 𝟙 _
  toOld : cartesianStableFamily (drop hr A).old x ⟶ F

attribute [instance] Lift.affine Lift.reduced

namespace Lift

variable {hr : 2 < 2 * g + n} {F : StableMarkedCurveFamily k g n} (B : Lift hr F)

abbrev source : StableMarkedCurveFamily k g (n + 1) :=
  cartesianStableFamily B.A.family B.x

abbrev target : StableMarkedCurveFamily k g n :=
  cartesianStableFamily (drop hr B.A).old B.x

abbrev c : B.source.prestable.curve ⟶ B.target.prestable.curve :=
  fibreMap B.x (drop hr B.A).c (drop hr B.A).over_base

abbrev contract : B.source.prestable.curve ⟶ F.prestable.curve :=
  B.c ≫ B.toOld.iso.hom

def point : k ⟶ F.prestable.curve := B.source.prestable.marks 0 ≫ B.contract

instance source_reduced : IsReduced B.source.prestable.curve :=
  actualPointedPrestableGeometricFibre_isReduced B.A.family.prestable B.x

instance source_noetherian : IsNoetherian B.source.prestable.curve :=
  actualPointedPrestableGeometricFibre_isNoetherian B.A.family.prestable B.x

theorem over_base : B.contract ≫ F.prestable.projection = B.source.prestable.projection := by
  rw [contract, Category.assoc, B.toOld.hom_over]
  exact fibreMap_snd B.x (drop hr B.A).c (drop hr B.A).over_base

theorem section_eq : B.point ≫ F.prestable.projection = 𝟙 _ := by
  rw [point, Category.assoc, B.over_base, B.source.prestable.section_eq]

theorem marks (t : Fin n) :
    B.source.prestable.marks t.succ ≫ B.contract = F.prestable.marks t := by
  have h : B.target.prestable.marks t = B.source.prestable.marks t.succ ≫ B.c :=
    fibre_mark (F := B.A.family) (G := (drop hr B.A).old) (drop hr B.A).over_base
      ((drop hr B.A).marks t).symm B.x
  rw [contract, ← Category.assoc, ← h]
  exact B.toOld.marks t

theorem point_eq_iff (t : Fin n) :
    B.point = F.prestable.marks t ↔ B.x ≫ B.A.family.prestable.marks 0 ≫ (drop hr B.A).c =
      B.x ≫ (drop hr B.A).old.prestable.marks t := by
  let D := drop hr B.A
  rw [point, contract, ← Category.assoc, ← B.toOld.marks, cancel_mono]
  have he : (B.source.prestable.marks 0 ≫ B.c) ≫ pullback.fst D.old.prestable.projection B.x =
      B.x ≫ B.A.family.prestable.marks 0 ≫ D.c := by
    rw [Category.assoc, c, fibreMap_fst, ← Category.assoc]
    exact (congrArg (· ≫ D.c) (cartesianMarks_fst _ _ _ B.A.family.prestable.section_eq 0)).trans
      (Category.assoc _ _ _)
  have ht := cartesianMarks_fst _ B.x _ D.old.prestable.section_eq t
  constructor
  · intro h
    exact he.symm.trans ((congrArg (· ≫ pullback.fst _ B.x) h).trans ht)
  intro h
  apply pullback.hom_ext
  · exact he.trans (h.trans ht.symm)
  rw [Category.assoc, c, fibreMap_snd]
  exact (B.source.prestable.section_eq 0).trans (B.target.prestable.section_eq t).symm

theorem point_eq {B' : Lift hr F} {a : B.source ⟶ B'.source}
    (ha : a.iso.hom ≫ B'.contract = B.contract) : B.point = B'.point := by
  rw [point, ← ha, ← Category.assoc, a.marks]
  rfl

end Lift

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
