import Papers.WP.Proof.AlgebraicGeometry.ActualBranchDiscCentre
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionSingularDisc

/-! The origin in the actual residue algebra of the finite projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open IsLocalRing


open WP.AlgebraicGeometry.UniversalSmoothing
  WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open TopologicalSpace
local notation:max "pt " R:max => Spec (CommRingCat.of R)

open BranchTrace NodeLaurent Polynomial WP.Geometry.NodeAlgebra
variable {V : Type} [CommRing V] [IsLocalRing V]
local notation "k" => ResidueField V
local notation "ι" => Spec.map (CommRingCat.ofHom (residue V))
variable {n : ℕ} {N : Scheme.{0}} (T : PointedPrestableFamily (pt V) 0 n)
  (j : N ⟶ T.curve)
local notation "q" => j ≫ T.projection
local notation "Y" => pullback (q) ι
local notation "r" => pullback.snd (q) ι
local notation "c" y:max => pullback.fst T.projection ι (induced j T.projection ι y)

open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {B A U : Type} [CommRing B] [CommRing A] [CommRing U]
    [Algebra V B] [Algebra V[X] A] [Algebra A B]
    [Algebra A U] [Algebra (ResidueField V) U] [Algebra (Polynomial (ResidueField V)) U]
local notation "L" => U ⊗[A] B
local notation "x₀" => algebraMap (Polynomial (k)) U X
local notation "x₁" => algebraMap U (L) (x₀)


omit [Algebra V B] [Algebra (ResidueField V) U] in
theorem parameter_eq (hu : ∀ x : V[X], algebraMap A U (algebraMap V[X] A x) =
    algebraMap (Polynomial (k)) U (x.map (residue V))) :
    algebraMap B (L) (algebraMap A B (algebraMap V[X] A X)) = x₁ := by
  rw [← IsScalarTower.algebraMap_apply A B (L),IsScalarTower.algebraMap_apply A U (L),hu,map_X]

variable [IsAlgClosed (ResidueField V)]

theorem line_centre [LocallyOfFiniteType (q)] [GeometricallyReduced (q)]
    (y : ↥(Y)) (hy : IsClosed ({y} : Set ↥(Y)))
    (D : Disc T.projection (c y) (lineCoordinate V))
    [Algebra (Localization.Away D.s) B] [Algebra (Localization.Away D.s) U]
    (w : pt B ⟶ N) [IsOpenImmersion w]
    (hw : IsPullback w (Spec.algebraMap (Localization.Away D.s) B) j D.inc)
    (hb : w ≫ j ≫ T.projection = Spec.algebraMap V B)
    (hu : ∀ x : V[X], algebraMap (Localization.Away D.s) U
      (algebraMap V[X] (Localization.Away D.s) x) =
      algebraMap (Polynomial (k)) U (x.map (residue V)))
    (hC : IsPullback (Spec.algebraMap B (U ⊗[Localization.Away D.s] B))
      (Spec.algebraMap (k) (U ⊗[Localization.Away D.s] B)) (Spec.algebraMap V B) ι) :
    let M := U ⊗[Localization.Away D.s] B
    _root_.IsReduced M ∧ ∃ v : M →ₐ[k] (k),
      v (algebraMap U M (x₀)) = 0 ∧
      (Good (Spec.algebraMap (k) M) (rational v) → Good (r) y) := by
  let _ : Algebra (Localization.Away (lineCoordinate V D.s)) B :=
    inferInstanceAs (Algebra (Localization.Away D.s) B)
  obtain ⟨h,_,v,_,hv,_,hg⟩ :=
    disc_centre T j y hy D w hw hb hC _ (parameter_eq (B := B) hu)
  exact ⟨h,v,hv,hg⟩
end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
