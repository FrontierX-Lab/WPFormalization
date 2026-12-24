import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDetachedField
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDetachedCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointFieldIntegralDescent

/-! Every field fibre of the detached curve has the residual genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open WP.Geometry.NodeIntersection WP.Geometry.NodeBranchFinite

local notation:max "pt " R:max => Spec (CommRingCat.of R)


open SepTree.Cutting

variable {S X : Scheme.{0}} {g n : ℕ}
    (s : S ⟶ pt ℂ) (E : StableMarkedCurveFamily S 1 1)
    (D : StableMarkedCurveFamily S (g + 1) n)
    {p : X ⟶ S} {a : S ⟶ X} {i : X ⟶ D.prestable.curve}
    {j : E.prestable.curve ⟶ D.prestable.curve}
    [IsClosedImmersion i] [IsClosedImmersion j]

include s in
theorem fibres [GeometricallyReduced p] [GeometricallyConnected p] (hg : 0 < g)
    (ha : a ≫ p = 𝟙 _) (hi : i ≫ D.prestable.projection = p)
    (hj : j ≫ D.prestable.projection = E.prestable.projection)
    (h : IsPullback a (E.prestable.marks 0) i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (K : Type) [Field K] (y : pt K ⟶ S) :
    Nonempty (PrestableFieldFibre (pullback.snd p y) g) ∧
      SmoothAt (pullback.snd p y) (sec y ha (IsLocalRing.closedPoint K)) := by
  let _ : CharZero K := actualPointedPrestableGeometricFibre_charZero y
    (s ≫ Spec.algebraMap ℚ ℂ)
  let _ : IsIntegral (pullback E.prestable.projection y) :=
    actualStableOnePointField_isIntegral_overField (cartesianStableFamily E y)
  let _ : IsReduced (pullback D.prestable.projection y) :=
    actualPointedPrestableGeometricFibre_isReduced D.prestable y
  let _ : ConnectedSpace ↥(pullback D.prestable.projection y) :=
    actualPointedPrestableGeometricFibre_connectedSpace D.prestable y
  let _ : IsReduced (pullback p y) := GeometricallyReduced.geometrically_isReduced y _ _
    (IsPullback.of_hasPullback _ _)
  let _ : ConnectedSpace ↥(pullback p y) :=
    GeometricallyConnected.geometrically_connectedSpace y _ _ (IsPullback.of_hasPullback _ _)
  obtain ⟨_,_,hs,hs'⟩ := cover ha (E.prestable.section_eq 0) hi hj h hc y
  exact field (sec_snd y ha) (fibreMap_snd y i hi) (fibreMap_snd y j hj) hs hs'
    (E.prestable.geometricFibres K y) (D.prestable.geometricFibres K y) hg

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach
