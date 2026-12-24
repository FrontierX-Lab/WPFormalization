import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedSmoothEtale

/-! Joint surjectivity and étaleness on the smooth locus for the same ordered charts. -/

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
locally of finite presentation, jointly surjective on all test families and
étale on the whole preimage of their smooth locus. -/
theorem exists_actualStableFourMarkedCoverEtaleOnSmooth :
    ∃ Y : Equiv.Perm (Fin 4) → Over (pullback p base),
      (∀ π, Nonempty ((actualStableChartComparison p base F (affineChart π)).obj.RepresentableBy
        (Y π))) ∧
      (∀ π, IsAffineHom ((Y π).hom ≫ l) ∧ LocallyOfFinitePresentation ((Y π).hom ≫ l) ∧
        Mono ((Y π).hom ≫ l) ∧ FormallyUnramified ((Y π).hom ≫ l) ∧
        UniversallyInjective ((Y π).hom ≫ l) ∧ LocallyQuasiFinite ((Y π).hom ≫ l)) ∧
      (∀ π, IsIso (pullback.snd ((Y π).hom ≫ l) (smoothPart F).ι) ∧
        Etale (pullback.snd ((Y π).hom ≫ l) (smoothPart F).ι) ∧
        Etale (pullback.fst ((Y π).hom ≫ l) (smoothPart F).ι ≫ (Y π).hom ≫ l)) ∧
      (∀ (T : Scheme.{0}) (t : T ⟶ S), ActualMarkedIrreducibleFibres (cartesianStableFamily F t) →
        ∀ π, IsIso (pullback.snd ((Y π).hom ≫ l) t)) ∧
      (∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S),
        ∃ (π : Equiv.Perm (Fin 4)) (z : Spec (CommRingCat.of K) ⟶ (Y π).left),
          z ≫ (Y π).hom ≫ l = y) ∧
      ∀ x : S, ∃ (π : Equiv.Perm (Fin 4)) (z : (Y π).left), ((Y π).hom ≫ l) z = x := by
  obtain ⟨Y, E, H, hs, ht⟩ := exists_actualStableFourMarkedMonomorphicCover p F
  have hm (π) : Mono ((Y π).hom ≫ l) := (H π).2.2.1
  exact ⟨Y, E, H, fun π => etale_on_smooth p F π (E π).some,
    fun _ t h π => iso_after_irreducible p F π (E π).some t h, hs, ht⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart
