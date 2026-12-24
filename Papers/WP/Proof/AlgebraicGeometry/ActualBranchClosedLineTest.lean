import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNodeGood
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionNodeSource

/-! The unramified generic line chart supplies the closed nodal point test. -/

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


theorem line_test [LocallyOfFiniteType (q)] [GeometricallyReduced (q)]
    (y : ↥(Y)) (hy : IsClosed ({y} : Set ↥(Y)))
    (D : Disc T.projection (c y) (lineCoordinate V))
    {B : Type} [CommRing B] [Algebra V B] [Algebra (Localization.Away D.s) B]
    [IsScalarTower V (Localization.Away D.s) B] [Module.Finite (Localization.Away D.s) B]
    [Algebra.HasGoingDown (Localization.Away D.s) B] [_root_.IsReduced B]
    (w : pt B ⟶ N) [IsOpenImmersion w]
    (hw : IsPullback w (Spec.algebraMap (Localization.Away D.s) B) j D.inc)
    (hb : w ≫ j ≫ T.projection = Spec.algebraMap V B)
    (h : LineGeneric V (Localization.Away D.s) B) : Good (r) y := by
  let A := Localization.Away D.s
  let U := Localization.Away (D.s.map (residue V))
  let _ : IsLocalization.Away (D.s.map (algebraMap V (k))) U :=
    inferInstanceAs (IsLocalization.Away (D.s.map (residue V)) U)
  obtain ⟨a,hu,he⟩ := basic_map (A := A) (U := U) («k» := k) D.s residue_surjective
  have hC := closed_pullback (B := B) D.s he
  obtain ⟨_,v,hv,hg⟩ := line_centre T j y hy D w hw hb he hC
  exact hg (line_good D.s D.unit hu he h v hv)
end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
