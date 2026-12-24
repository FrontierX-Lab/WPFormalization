import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexFppfStack
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointEtaleChartRestriction

/-! A pair of fixed affine étale charts for the stable one-pointed genus-one stack. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves
open WeierstrassProjective

local notation "ground" => Spec (CommRingCat.of ℂ)
local notation "q" => actualOnePointNormalizedChartGround
local notation "G" => actualOnePointFixedNormalizedEtaleChart

variable {S : Scheme.{0}} (p : S ⟶ ground) (F : StableMarkedCurveFamily S 1 1)

/-- Over any complex scheme, pull back both fixed charts along the original test
family. The resulting étale maps are jointly surjective and have sections jointly
on an étale cover of the test scheme. -/
theorem exists_actualStableOnePointEtaleAtlasPullback :
    ∃ Y : Bool → Over (pullback p q),
      (∀ b, Nonempty ((actualStableChartComparison p q F (G b)).obj.RepresentableBy (Y b))) ∧
      (∀ b, Etale ((Y b).hom ≫ pullback.fst p q)) ∧
      (∀ s : S, ∃ (b : Bool) (z : (Y b).left), ((Y b).hom ≫ pullback.fst p q) z = s) ∧
      ∃ U : Scheme.Cover.{0, 0} Scheme.etalePrecoverage S,
        ∀ i : U.I₀, ∃ (b : Bool) (k : U.X i ⟶ (Y b).left),
          k ≫ (Y b).hom ≫ pullback.fst p q = U.f i := by
  classical
  choose Y h using fun b => exists_actualStableChartPullback p q F (G b) (by decide)
  let e (b : Bool) := (h b).1.some
  exact ⟨Y, fun b => ⟨e b⟩, fun b => ChartRestriction.etale p F b (Y b) (e b),
    actualStableOnePointChartJointlySurjective p F Y e,
    exists_actualStableOnePointChartJointLifts p F Y e⟩

/-- The original fppf stack has proper finite formally unramified diagonal and the
two actual normalized affine lines as a jointly surjective étale atlas. -/
theorem actualStableOnePointEtaleAtlas :
    (actualStableComplexMarkedFamilyPseudofunctor 1 1).IsStack
        (Scheme.fppfTopology.over ground) ∧
    (∀ {T : Scheme.{0}} (_ : T ⟶ ground) (A B : StableMarkedCurveFamily T 1 1),
      ∃ Y : Over T, Nonempty ((actualStableMarkedIsomorphismFppfSheaf A B).obj.RepresentableBy Y) ∧
        IsProper Y.hom ∧ IsFinite Y.hom ∧ FormallyUnramified Y.hom) ∧
    (∀ {T : Scheme.{0}} (z : T ⟶ ground) (A : StableMarkedCurveFamily T 1 1),
      ∃ Y : Bool → Over (pullback z q),
        (∀ b, Nonempty ((actualStableChartComparison z q A (G b)).obj.RepresentableBy (Y b))) ∧
        (∀ b, Etale ((Y b).hom ≫ pullback.fst z q)) ∧
        (∀ t : T, ∃ (b : Bool) (v : (Y b).left), ((Y b).hom ≫ pullback.fst z q) v = t)) := by
  refine ⟨actualStableComplexMarkedFamily_isStack 1 1 (by decide), ?_, ?_⟩
  · intro T z A B
    obtain ⟨Y, e, hf, hu⟩ :=
      exists_actualStableOnePoint_finite_formallyUnramified_fppfDiagonal A B z
    exact ⟨Y, e, inferInstance, hf, hu⟩
  · intro T z A
    obtain ⟨Y, e, h, hs, _⟩ := exists_actualStableOnePointEtaleAtlasPullback z A
    exact ⟨Y, e, h, hs⟩

end WP.AlgebraicGeometry.MarkedCurves
