import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedAffineUniversalInjectivity

/-! The explicit affine cover of the full four-pointed stack. -/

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

/-- Every pullback of this finite collection of actual affine charts is jointly
surjective, over every geometric field without extending the field. The represented
projections are affine, locally finitely presented, universally injective and
locally quasi-finite. -/
theorem exists_actualStableFourMarkedAffineCover :
    ∃ Y : Equiv.Perm (Fin 4) → Over (pullback p base),
      (∀ π, Nonempty ((actualStableChartComparison p base F (affineChart π)).obj.RepresentableBy
        (Y π))) ∧
      (∀ π, IsAffineHom ((Y π).hom ≫ l) ∧ LocallyOfFinitePresentation ((Y π).hom ≫ l) ∧
        UniversallyInjective ((Y π).hom ≫ l) ∧ LocallyQuasiFinite ((Y π).hom ≫ l)) ∧
      (∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
        ∃ (π : Equiv.Perm (Fin 4)) (z : Spec (CommRingCat.of K) ⟶ (Y π).left),
          z ≫ (Y π).hom ≫ l = y) ∧
      ∀ x : S, ∃ (π : Equiv.Perm (Fin 4)) (z : (Y π).left), ((Y π).hom ≫ l) z = x := by
  choose Y hY using affine_representative p F
  have h (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S) :
      ∃ (π : Equiv.Perm (Fin 4)) (z : Spec (CommRingCat.of K) ⟶ (Y π).left),
        z ≫ (Y π).hom ≫ l = y := by
    obtain ⟨π, w, hw, ⟨b⟩⟩ := geometric_patch_lift p F y
    let e := (hY π).1.some
    let u : Over.mk (pullback.lift y w hw) ⟶ Y π :=
      (e.homEquiv (X := Over.mk (pullback.lift y w hw))).symm
        ((actualStableChartPointEquiv p base F (affineChart π) y w hw).symm b)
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
