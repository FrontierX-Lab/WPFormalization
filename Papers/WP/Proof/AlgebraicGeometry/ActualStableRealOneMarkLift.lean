import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealCompactCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveUniversalGlobalLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableUniversalAllTests

/-! Lifting a single marked point by properness of the actual universal curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology
variable (hr : 2 < 2 * g + n)

open Filter ComplexEtale.Ultra
local notation:max "pt " R:max => Spec (CommRingCat.of R)


variable {V L : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field L] [Algebra V L] [IsFractionRing V L]

local notation "f" => Spec.algebraMap V L

def fieldObject (p : pt L ⟶ K) (F : StableMarkedCurveFamily (pt L) g n) : Family g n :=
  ⟨_, inferInstance, p, F⟩

set_option maxRecDepth 5800 in
-- The diagonal expansion retains the original base, including at a node.
theorem extend_one_mark (h : 2 < 2 * g) (u : pt V ⟶ K)
    (F : StableMarkedCurveFamily (pt L) g 1)
    (Y : Family g 0) [Y.base.IsSeparated] (s : pt V ⟶ Y.base)
    (hs : s ≫ Y.ground = u)
    (w : ((forgetPoint h).obj (fieldObject (f ≫ u) F)).family ⟶
      cartesianStableFamily Y.family (f ≫ s)) :
    ∃ B : StableMarkedCurveFamily (pt V) g 1, Nonempty (F ⟶ cartesianStableFamily B f) := by
  let X := fieldObject (f ≫ u) F
  let Z := (forgetPoint h).obj X
  have e : (f ≫ s) ≫ Y.ground = Z.ground := (Category.assoc _ _ _).trans
    (congrArg (f ≫ ·) hs)
  let a := (arrowEquiv Y Z (f ≫ s) e).symm w
  let T : markedOverCurve h Y := CostructuredArrow.mk a.val
  let D := diagonalExpansion h Y
  obtain ⟨b⟩ := diagonalExpansionImage_all h Y T
  let t := retainedTest h Y T
  have ht : t ≫ Y.family.prestable.projection = f ≫ s :=
    (retainedTest_projection h Y T).trans a.property
  let Q : ValuativeCommSq Y.family.prestable.projection :=
    { R := V, «K» := L, i₁ := t, i₂ := s, commSq := ⟨ht⟩ }
  have hp := Y.family.prestable.proper
  rw [IsProper.eq_valuativeCriterion] at hp
  have hv : ValuativeCriterion Y.family.prestable.projection := hp.1.1.1
  obtain ⟨y,hy,_⟩ := (hv.existence Q).exists_lift
  have hb : b.left.baseMap = f ≫ y := (diagonalExpansion_base h Y b).trans hy.symm
  have hh : (f ≫ y) ≫ D.left.ground = X.ground :=
    (congrArg (· ≫ D.left.ground) hb.symm).trans b.left.ground_eq
  let c := arrowEquiv D.left X (f ≫ y) hh ⟨b.left,hb⟩
  exact ⟨cartesianStableFamily D.left.family y,
    ⟨c ≫ ((cartesianStableFamilyComposition y f).app D.left.family).inv⟩⟩


end WP.AlgebraicGeometry.MarkedCurves.StableReal
