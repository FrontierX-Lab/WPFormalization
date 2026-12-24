import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedSocleLifting

/-! The boundary lifting problem suffices for the full actual conic atlas. -/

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


/-- Given the one local lifting property, every chart passes the infinitesimal
criterion after pullback along any stable test family. -/
theorem chart_small_extension (h : BoundaryTest) (π : Equiv.Perm (Fin 4))
    {Y : Over (pullback p base)}
    (e : (actualStableChartComparison p base F (affineChart π)).obj.RepresentableBy Y) :
    SmallExtension.Test (Y.hom ≫ l) := by
  intro R _ _ a ha ha' hm s x hx
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a})))
  let b := pullback.snd p base
  let z := x ≫ Y.hom ≫ b
  have hz : (i ≫ s) ≫ p = z ≫ base := by
    change x ≫ Y.hom ≫ l = i ≫ s at hx
    rw [← hx]
    simp only [z, b, Category.assoc, pullback.condition]
  have he : x ≫ Y.hom = pullback.lift (i ≫ s) z hz := by
    apply pullback.hom_ext
    · rw [Category.assoc, hx, pullback.lift_fst]
    rw [Category.assoc, pullback.lift_snd]
  let u : Over.mk (pullback.lift (i ≫ s) z hz) ⟶ Y := Over.homMk x he
  let f := actualStableChartPointEquiv p base F (affineChart π) (i ≫ s) z hz
    (e.homEquiv u)
  let f' := ((cartesianStableFamilyComposition s i).app F).hom ≫ f
  obtain ⟨w, hw, ⟨k⟩⟩ := lift_small h a ha ha' hm (s ≫ p)
    (cartesianStableFamily F s) π z ((Category.assoc i s p).symm.trans hz) f'
  let v : Over.mk (pullback.lift s w hw) ⟶ Y :=
    (e.homEquiv (X := Over.mk (pullback.lift s w hw))).symm
      ((actualStableChartPointEquiv p base F (affineChart π) s w hw).symm k)
  refine ⟨v.left, ?_⟩
  rw [← Category.assoc, Over.w]
  exact pullback.lift_fst _ _ _

/-- The last boundary problem has no geometric field, label or overlap conditions.
Solving it gives an étale jointly surjective family with the actual comparisons. -/
theorem etale_atlas_of_boundary (h : BoundaryTest) :
    ∃ Y : Equiv.Perm (Fin 4) → Over (pullback p base),
      (∀ π, Nonempty ((actualStableChartComparison p base F (affineChart π)).obj.RepresentableBy
        (Y π))) ∧
      (∀ π, IsAffineHom ((Y π).hom ≫ l) ∧ LocallyOfFinitePresentation ((Y π).hom ≫ l) ∧
        Etale ((Y π).hom ≫ l) ∧ Mono ((Y π).hom ≫ l) ∧ FormallyUnramified ((Y π).hom ≫ l) ∧
        UniversallyInjective ((Y π).hom ≫ l) ∧ LocallyQuasiFinite ((Y π).hom ≫ l)) ∧
      (∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
        ∃ (π : Equiv.Perm (Fin 4)) (z : Spec (CommRingCat.of K) ⟶ (Y π).left),
          z ≫ (Y π).hom ≫ l = y) ∧
      ∀ x : S, ∃ (π : Equiv.Perm (Fin 4)) (z : (Y π).left), ((Y π).hom ≫ l) z = x := by
  obtain ⟨Y, E, H, hs, ht⟩ := exists_actualStableFourMarkedMonomorphicCover p F
  refine ⟨Y, E, ?_, hs, ht⟩
  intro π
  obtain ⟨ha, hp, hm, hu, hi, hq⟩ := H π
  have he := SmallExtension.etale _ (chart_small_extension p F h π (E π).some)
  exact ⟨ha, hp, he, hm, hu, hi, hq⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart
