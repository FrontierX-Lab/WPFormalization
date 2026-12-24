import Papers.WP.Proof.AlgebraicGeometry.ActualStableChartUniqueLifts

/-! Unramified monomorphic affine charts of the full four-pointed stack. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry WP.Geometry.ThreePatchBase WP.AlgebraicGeometry.MarkedCurves
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

local notation "model" => globalFourMarkedStableFamily ℂ
local notation "axis" => lineStructureMorphism ℂ
local notation "inclusion" => openPatch ℂ 0
local notation "base" => inclusion ≫ axis

variable {K : Type} [Field K]

variable {S : Scheme.{0}} (p : S ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily S 0 4)
local notation "l" => pullback.fst p base

/-- The actual chart comparison projections are affine, unramified monomorphisms
of finite presentation, jointly surjective on all test families. -/
theorem exists_actualStableFourMarkedMonomorphicCover :
    ∃ Y : Equiv.Perm (Fin 4) → Over (pullback p base),
      (∀ π, Nonempty ((actualStableChartComparison p base F (affineChart π)).obj.RepresentableBy
        (Y π))) ∧
      (∀ π, IsAffineHom ((Y π).hom ≫ l) ∧ LocallyOfFinitePresentation ((Y π).hom ≫ l) ∧
        Mono ((Y π).hom ≫ l) ∧ FormallyUnramified ((Y π).hom ≫ l) ∧
        UniversallyInjective ((Y π).hom ≫ l) ∧ LocallyQuasiFinite ((Y π).hom ≫ l)) ∧
      (∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
        ∃ (π : Equiv.Perm (Fin 4)) (z : Spec (CommRingCat.of K) ⟶ (Y π).left),
          z ≫ (Y π).hom ≫ l = y) ∧
      ∀ x : S, ∃ (π : Equiv.Perm (Fin 4)) (z : (Y π).left), ((Y π).hom ≫ l) z = x := by
  obtain ⟨Y, E, H, hs, ht⟩ := exists_actualStableFourMarkedAffineCover p F
  refine ⟨Y, E, ?_, hs, ht⟩
  intro π
  obtain ⟨ha, hp, hi, hf⟩ := H π
  have hm := chart_product_mono p base F (affineChart π) (by decide) (E π).some
  have hu := comparison_unique_lifts p base F (affineChart π) (E π).some
    (fun _ _ a => dual_constant π a)
  exact ⟨ha, hp, DualTest.mono _ hu, DualTest.unramified _ hu, hi, hf⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart
