import Papers.WP.Proof.AlgebraicGeometry.ActualBranchClosedLineTest

/-! The two branches above the generic quadratic chart give the closed nodal point test. -/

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
variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
local notation "k" => ResidueField V
local notation "ι" => Spec.map (CommRingCat.ofHom (residue V))
variable {n : ℕ} {N : Scheme.{0}} (T : PointedPrestableFamily (pt V) 0 n)
  (j : N ⟶ T.curve)
local notation "q" => j ≫ T.projection
local notation "Y" => pullback (q) ι
local notation "r" => pullback.snd (q) ι
local notation "c" y:max => pullback.fst T.projection ι (induced j T.projection ι y)

variable [CharZero (ResidueField V)] [IsAlgClosed (ResidueField V)]
attribute [local instance] Algebra.TensorProduct.rightAlgebra


theorem node_test [LocallyOfFiniteType (q)] [GeometricallyReduced (q)]
    (y : ↥(Y)) (hy : IsClosed ({y} : Set ↥(Y))) (hj : GeneralizingMap j)
    {d : V} (hd : d ∈ maximalIdeal V) (D : Disc T.projection (c y) (quadraticCoordinate d))
    {B : Type} [CommRing B] [Algebra V B] [Algebra (Localization.Away D.s) B]
    [IsScalarTower V (Localization.Away D.s) B] [Module.Finite (Localization.Away D.s) B]
    [Algebra.HasGoingDown (Localization.Away D.s) B] [_root_.IsReduced B]
    [Algebra (Localization.Away (quadraticCoordinate d D.s)) B]
    [Algebra (NodeRing V d) B] [Algebra V[X] B] [IsScalarTower V (NodeRing V d) B]
    [IsScalarTower (NodeRing V d) (Localization.Away (quadraticCoordinate d D.s)) B]
    [IsScalarTower V[X] (Localization.Away D.s) B]
    (hx : algebraMap (NodeRing V d) B (nodeX d + nodeY d) = algebraMap V[X] B X)
    (w : pt B ⟶ N) [IsOpenImmersion w]
    (hw : IsPullback w (Spec.algebraMap (Localization.Away (quadraticCoordinate d D.s)) B) j D.inc)
    (hb : w ≫ j ≫ T.projection = Spec.algebraMap V B)
    (h : NodeGeneric d (Localization.Away D.s) B) : Good (r) y := by
  let A := Localization.Away D.s
  let U := Localization.Away (D.s.map (residue V))
  let _ : IsLocalization.Away (D.s.map (algebraMap V (k))) U :=
    inferInstanceAs (IsLocalization.Away (D.s.map (residue V)) U)
  obtain ⟨a,hu,he⟩ := basic_map (A := A) (U := U) («k» := k) D.s residue_surjective
  have hC := closed_pullback (B := B) D.s he
  obtain ⟨_,v,hv,ht,hg⟩ := node_centre T j y hy hj hd D hx w hw hb he hC
  exact hg (node_good D.s D.unit hu he hd hx h ht v hv)
end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
