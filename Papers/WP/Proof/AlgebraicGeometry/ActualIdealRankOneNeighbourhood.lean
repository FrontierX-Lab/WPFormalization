import Papers.WP.Proof.AlgebraicGeometry.LocalMarkingLineDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualRelativeProjRegularOpen
import Papers.WP.Proof.AlgebraicGeometry.FlatIdealAndDualBaseChange

/-! Spreading a rank-one ideal from an original curve stalk to an original affine open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TensorProduct

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)

/-- A regular principal ideal on the original stalk is a line on a principal
open of the original affine scheme about that point. -/
theorem actualIdealRankOne_spreads (x : PrimeSpectrum R)
    (r : Localization.AtPrime x.asIdeal)
    (h : I.map (algebraMap R (Localization.AtPrime x.asIdeal)) = Ideal.span {r})
    (hr : r ∈ nonZeroDivisorsRight (Localization.AtPrime x.asIdeal)) :
    ∃ d : R, d ∉ x.asIdeal ∧ Nonempty (LocalizedModule.Away d I ≃ₗ[Localization.Away d] Localization.Away d) := by
  let S := Localization.AtPrime x.asIdeal
  let J := I.map (algebraMap R S)
  let : x.asIdeal.IsPrime := x.isPrime
  let : Module.Flat R S := IsLocalization.flat S x.asIdeal.primeCompl
  let : Module.FinitePresentation R I := Module.finitePresentation_of_finite _ _
  let e : S ≃ₗ[S] J :=
    (LinearEquiv.ofInjective (LinearMap.toSpanSingleton S S r)
      (LinearMap.ker_eq_bot.mp (LinearMap.ker_toSpanSingleton_eq_bot_iff.mpr hr))).trans
        (LinearEquiv.ofEq _ _ ((LinearMap.range_toSpanSingleton (R := S) (M := S) r).trans h.symm))
  let M : LocalizedModule x.asIdeal.primeCompl I ≃ₗ[S] S :=
    LocalizedModule.equivTensorProduct x.asIdeal.primeCompl I ≪≫ₗ flatIdealBaseChange I ≪≫ₗ e.symm
  exact localizedMarkingLine_spreads x M

namespace MarkedCurves

variable {X : Scheme.{0}} [IsLocallyNoetherian X]
  (I : X.IdealSheafData) (U : X.affineOpens)
private abbrev A := Γ(X, U.val)

/-- The point of the original affine curve has an original affine neighbourhood
on which its defining ideal is a line. -/
theorem actualIdealRankOne_neighbourhoodOfStalk
    (x : Spec (A U)) (r : Localization.AtPrime x.asIdeal)
    (h : (I.ideal U).map (algebraMap (A U) (Localization.AtPrime x.asIdeal)) = Ideal.span {r})
    (hr : r ∈ nonZeroDivisorsRight (Localization.AtPrime x.asIdeal)) :
    ∃ V : X.affineOpens, V ≤ U ∧ U.property.fromSpec x ∈ V.val ∧
      Nonempty (I.ideal V ≃ₗ[A V] A V) := by
  let : IsNoetherianRing (A U) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨d, hd, ⟨e⟩⟩ := actualIdealRankOne_spreads (I.ideal U) x r h hr
  let V : X.affineOpens := ⟨X.basicOpen d, U.property.basicOpen d⟩
  let hV : V.val ≤ U.val := X.basicOpen_le d
  let a := X.presheaf.map (homOfLE hV).op
  let : Algebra (A U) (A V) := a.hom.toAlgebra
  let : IsLocalization.Away d (A V) := U.property.isLocalization_basicOpen d
  let : Module.Flat (A U) (A V) := IsLocalization.flat _ (Submonoid.powers d)
  let T := Localization.Away d
  let t := IsLocalization.algEquiv (Submonoid.powers d) T (A V)
  let : Algebra T (A V) := t.toRingHom.toAlgebra
  let : IsScalarTower (A U) T (A V) := IsScalarTower.of_algebraMap_eq fun z => (t.commutes z).symm
  let e₀ : T ⊗[A U] I.ideal U ≃ₗ[T] T :=
    (LocalizedModule.equivTensorProduct (Submonoid.powers d) (I.ideal U)).symm ≪≫ₗ e
  let e₁ : (A V) ⊗[A U] I.ideal U ≃ₗ[A V] A V :=
    (AlgebraTensorModule.cancelBaseChange (A U) T (A V) (A V) (I.ideal U)).symm ≪≫ₗ
      AlgebraTensorModule.congr (LinearEquiv.refl _ _) e₀ ≪≫ₗ AlgebraTensorModule.rid T _ _
  have hI : (I.ideal U).map (algebraMap (A U) (A V)) = I.ideal V := I.map_ideal hV
  have hE : Nonempty (I.ideal V ≃ₗ[A V] A V) := by
    rw [← hI]
    exact ⟨(flatIdealBaseChange (I.ideal U)).symm ≪≫ₗ e₁⟩
  refine ⟨V, hV, ?_, hE⟩
  change x ∈ U.property.fromSpec ⁻¹ᵁ X.basicOpen d
  rw [U.property.fromSpec_preimage_basicOpen]
  exact hd

end MarkedCurves

end WP.AlgebraicGeometry
