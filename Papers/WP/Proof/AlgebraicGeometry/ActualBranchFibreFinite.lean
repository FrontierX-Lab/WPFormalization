import Papers.WP.Proof.AlgebraicGeometry.ActualBranchGeneralizingPullback

/-! Finiteness on each valuation fibre, then after all field extensions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {N D S Y : Scheme.{0}} (j : N ⟶ D) (p : D ⟶ S)

theorem induced_change {X : Scheme.{0}} (y : Y ⟶ S) (x : X ⟶ S)
    (a : X ⟶ Y) (ha : a ≫ y = x) [IsFinite (induced j p y)] :
    IsFinite (induced j p x) := by
  let v : pullback p x ⟶ pullback p y :=
    pullback.lift (pullback.fst p x) (pullback.snd p x ≫ a)
      (by rw [Category.assoc, ha, pullback.condition])
  have hv : v ≫ pullback.fst p y = pullback.fst p x := pullback.lift_fst _ _ _
  have e := induced_pullback j p y
  obtain ⟨u, hu, hu'⟩ := e.exists_lift (pullback.fst (j ≫ p) x) (induced j p x ≫ v)
    (by rw [Category.assoc, hv]; exact (induced_pullback j p x).w)
  have he : IsPullback u (induced j p x) (induced j p y) v :=
    IsPullback.of_right (by rw [hu, hv]; exact induced_pullback j p x) hu' e
  exact MorphismProperty.of_isPullback he inferInstance

variable [IsIntegralHom j] [LocallyOfFiniteType p] [GeometricallyReduced (j ≫ p)]

set_option maxHeartbeats 1200000 in
-- The intermediate pullback is along the actual residue field, hence a preimmersion.
theorem fibre_finite (c : S ⟶ Spec (CommRingCat.of ℂ))
    (hg : GeneralizingMap j) (h : FiniteGeometricLifts j)
    {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :
    IsFinite (induced j p y) := by
  let x := y (IsLocalRing.closedPoint K)
  let v := S.fromSpecResidueField x
  let L := S.residueField x
  let ρ := Spec.preimage (v ≫ c)
  let _ := ρ.hom.toAlgebra
  have : CharZero L := charZero_of_injective_algebraMap (R := ℂ) ρ.hom.injective
  have : IsPreimmersion (pullback.fst p v) := inferInstance
  have : IsReduced (pullback (j ≫ p) v) :=
    GeometricallyReduced.geometrically_isReduced _ _ _ (.of_hasPullback _ _)
  have e := induced_pullback j p v
  have : IsIntegralHom (induced j p v) := MorphismProperty.of_isPullback e inferInstance
  have : IsFinite (induced j p v) := finite_of_generalizing (K := L)
    (induced j p v) (pullback.snd p v) (pull_generalizing e hg) (h.pull e)
  exact induced_change j p v y (Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo y)))
    (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField _ _ _)


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
