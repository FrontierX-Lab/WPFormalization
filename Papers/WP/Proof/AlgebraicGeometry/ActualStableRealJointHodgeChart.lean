import Papers.WP.Proof.AlgebraicGeometry.ActualReducedEtaleCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexPrincipalFiniteProjection

/-! Finite relative line projections on reduced noetherian charts of smooth complex bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

variable {S : Scheme.{0}} {g n : ℕ}

/-- The projection is defined on the actual restriction to a neighbourhood of the given point. -/
theorem chart (b : S ⟶ Spec (CommRingCat.of ℂ)) [Smooth b]
    (F : StableMarkedCurveFamily S g n) (hr : 2 < 2 * g + n) (x : S) :
    ∃ (R : CommRingCat.{0}) (_ : _root_.IsReduced R) (_ : IsNoetherianRing R)
      (u : Spec R ⟶ S), IsOpenImmersion u ∧ x ∈ Set.range u ∧
        ∃ (ρ : Polynomial ℂ →+* R) (f : pullback F.prestable.projection u ⟶ Line ℂ R ρ),
          IsFinite f ∧ f ≫ toBase ℂ R ρ = pullback.snd F.prestable.projection u := by
  obtain ⟨A,v,z,hz,hv⟩ : ∃ (A : CommRingCat.{0}) (v : Spec A ⟶ S) (z : Spec A),
      v z = x ∧ IsOpenImmersion v := by
    obtain ⟨i,y,hy⟩ := S.affineCover.exists_eq x
    exact ⟨_, S.affineCover.f i, y, hy, inferInstance⟩
  let _ : Algebra ℂ A := (Spec.preimage (v ≫ b)).hom.toAlgebra
  obtain ⟨r, hr', ρ, E, hE, he, _⟩ :=
    exists_actualStableComplexPrincipalFiniteProjection (cartesianStableFamily F v) hr z
  let R := CommRingCat.of (Localization.Away r)
  let a := Spec.algebraMap A (Localization.Away r)
  have ha : z ∈ a.opensRange := by
    rw [show a.opensRange = PrimeSpectrum.basicOpen r from
      Scheme.Hom.opensRange_localizationAway (R := A) r]
    exact hr'
  obtain ⟨y, hy⟩ := ha
  have hred : _root_.IsReduced R :=
    (affine_isReduced_iff R).mp (actualSmooth_isReduced ((a ≫ v) ≫ b))
  have hno : IsNoetherianRing R :=
    isLocallyNoetherian_Spec.mp (LocallyOfFiniteType.isLocallyNoetherian ((a ≫ v) ≫ b))
  let e := pullbackLeftPullbackSndIso F.prestable.projection v a
  refine ⟨R, hred, hno, a ≫ v, inferInstance, ⟨y, (congrArg v hy).trans hz⟩,
    ρ, e.inv ≫ E, inferInstance, ?_⟩
  rw [Category.assoc, he]
  exact pullbackLeftPullbackSndIso_inv_snd_snd F.prestable.projection v a

end WP.AlgebraicGeometry.MarkedCurves.Hodge
