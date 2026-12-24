import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedStableChart
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchResidualStable
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationForgetJoin
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyOverForgetPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalGluedFieldDichotomy
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkStableLocusOpen

/-! Contraction on a reduced affine chart and compatibility on a comparison of charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable TopologicalSpace SepTree.Cutting
open StableMarkedFamilyOver
local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {S : Scheme.{0}} {g n : ℕ}

/-- Stability of the retained markings over all geometric points above a given point. -/
def Keeps (A : PointedPrestableFamily S g (n + 1)) (x : S) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (y : pt K ⟶ S),
    y (IsLocalRing.closedPoint K) = x → Retained y A

/-- A single map on the original chart, preserving the remaining sections and
invertible on every fibre already stable after the first section is removed. -/
structure Drop (A : StableMarkedCurveFamily S g (n + 1)) where
  old : StableMarkedCurveFamily S g n
  c : A.prestable.curve ⟶ old.prestable.curve
  over_base : c ≫ old.prestable.projection = A.prestable.projection
  onto : Surjective c
  marks : ∀ t : Fin n, A.prestable.marks t.succ ≫ c = old.prestable.marks t
  keeps : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : pt K ⟶ S),
    Keeps A.prestable (y (IsLocalRing.closedPoint K)) → IsIso (fibreMap y c over_base)
  desc : Descends A.prestable.projection (A.prestable.marks 0) c

attribute [instance] Drop.onto

variable {A B : M g (n + 1)}

/-- Compatibility requested of the maps on two charts along one Cartesian comparison. -/
def Compatible (a : A ⟶ B) (D : Drop A.family) (E : Drop B.family) : Prop :=
  ∃ w : D.old.prestable.curve ⟶ E.old.prestable.curve,
    IsPullback w D.old.prestable.projection E.old.prestable.projection a.baseMap ∧
    D.c ≫ w = a.totalMap ≫ E.c

theorem compatible_marks (a : A ⟶ B) (D : Drop A.family) (E : Drop B.family)
    {w : D.old.prestable.curve ⟶ E.old.prestable.curve} (he : D.c ≫ w = a.totalMap ≫ E.c)
    (t : Fin n) : D.old.prestable.marks t ≫ w = a.baseMap ≫ E.old.prestable.marks t := by
  rw [← D.marks,Category.assoc,he,← Category.assoc,a.marks,Category.assoc,E.marks]

/-- One assignment natural for all morphisms between the affine charts. -/
structure DropSystem (g n : ℕ) where
  obj : ∀ A : M g (n + 1), [IsAffine A.base] → [IsReduced A.base] → Drop A.family
  map : ∀ {A B : M g (n + 1)} [IsAffine A.base] [IsReduced A.base] [IsAffine B.base]
    [IsReduced B.base] (a : A ⟶ B), Compatible a (obj A) (obj B)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
