import Papers.WP.Proof.AlgebraicGeometry.ActualGlobalFourMarkedGeometricLifts

/-! Arbitrary base changes of the projective charts for all stable four-marked curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry WP.Geometry.GlobalBoundary WP.Geometry.GlobalFourMarked
open WP.Geometry.ThreePatchBase
open scoped WP.Geometry.ThreePatchBase

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

local notation "model" => globalFourMarkedStableFamily ℂ
local notation "axis" => lineStructureMorphism ℂ

variable {S : Scheme.{0}} (p : S ⟶ Spec (CommRingCat.of ℂ))
    (F : StableMarkedCurveFamily S 0 4)

local notation "l" => pullback.fst p axis
local notation "r" => pullback.snd p axis

private theorem representative (π : Equiv.Perm (Fin 4)) :
    ∃ Y : Over (pullback p axis),
      Nonempty ((actualStableChartComparison p axis F (chart π)).obj.RepresentableBy Y) ∧
      Mono Y.hom ∧ IsAffineHom Y.hom ∧ LocallyOfFinitePresentation (Y.hom ≫ l) ∧
      QuasiCompact (Y.hom ≫ l) ∧ IsSeparated (Y.hom ≫ l) := by
  have : IsProper axis := ProjectiveLineRigidity.lineStructure_proper ℂ
  have : Smooth axis := originalProjectiveLine_smooth ℂ
  obtain ⟨Y, he, hm, ha, hp, _, _⟩ := exists_actualStableGenusZeroMonomorphicDiagonal
    (cartesianStableFamily F l) (cartesianStableFamily (chart π) r) (l ≫ p) (by decide)
  exact ⟨Y, he, hm, ha, by infer_instance, by infer_instance, by infer_instance⟩

/-- The explicit global projective families, up to relabelling, give jointly
surjective comparisons over every original four-pointed family, with no restriction
on the geometric fibres or on the base. The comparisons over the product are affine
monomorphisms and their projections are separated and of finite presentation. -/
theorem exists_actualStableFourMarkedProjectiveCover :
    ∃ Y : Equiv.Perm (Fin 4) → Over (pullback p axis),
      (∀ π, Nonempty ((actualStableChartComparison p axis F (chart π)).obj.RepresentableBy
        (Y π))) ∧
      (∀ π, Mono (Y π).hom ∧ IsAffineHom (Y π).hom ∧
        LocallyOfFinitePresentation ((Y π).hom ≫ l) ∧
        QuasiCompact ((Y π).hom ≫ l) ∧ IsSeparated ((Y π).hom ≫ l)) ∧
      (∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
        ∃ (π : Equiv.Perm (Fin 4)) (z : Spec (CommRingCat.of K) ⟶ (Y π).left),
          z ≫ (Y π).hom ≫ l = y) ∧
      ∀ x : S, ∃ (π : Equiv.Perm (Fin 4)) (z : (Y π).left), ((Y π).hom ≫ l) z = x := by
  choose Y hY using representative p F
  have h (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S) :
      ∃ (π : Equiv.Perm (Fin 4)) (z : Spec (CommRingCat.of K) ⟶ (Y π).left),
        z ≫ (Y π).hom ≫ l = y := by
    obtain ⟨π, w, hw, ⟨b⟩⟩ := geometric_lift p F y
    let e := (hY π).1.some
    let u : Over.mk (pullback.lift y w hw) ⟶ Y π :=
      (e.homEquiv (X := Over.mk (pullback.lift y w hw))).symm
        ((actualStableChartPointEquiv p axis F (chart π) y w hw).symm b)
    refine ⟨π, u.left, ?_⟩
    rw [← Category.assoc, Over.w]
    exact pullback.lift_fst _ _ _
  refine ⟨Y, fun π => (hY π).1, fun π => (hY π).2, h, ?_⟩
  intro x
  let k := S.residueField x
  let K := AlgebraicClosure k
  let a := Spec.algebraMap k K
  let y := a ≫ S.fromSpecResidueField x
  obtain ⟨π, z, hz⟩ := h K y
  refine ⟨π, z (IsLocalRing.closedPoint K), ?_⟩
  rw [← Scheme.Hom.comp_apply, hz]
  exact S.fromSpecResidueField_apply x (a (IsLocalRing.closedPoint K))

end WP.AlgebraicGeometry.MarkedCurves.FourChart
