import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationGaugeFactor

/-! The algebraic generic comparison is a unit on each normal affine model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.SectionConormal WP.Geometry.Prestable
open ArbitraryLogarithmic

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation

variable {R : Type} [CommRing R] [IsIntegrallyClosed R] [Algebra ℂ R]
    {L : Type} [Field L] [Algebra R L] [IsFractionRing R L]
    {K : Type} [Field K] [Algebra L K] [Algebra R K] [IsScalarTower R L K] [IsAlgClosed K]
    {g n : ℕ}
    {S T : Scheme.{0}} (F : StableMarkedCurveFamily S g n)
    (G : StableMarkedCurveFamily T g (n + 1))
    (p : pt K ⟶ S) (q : pt K ⟶ T) (k : Fin (n + 1))
    (hr : 2 < 2 * g + n) (x : TripleFrame F) (v : TripleFrame G)
    (r : unit T ≅ markedCotangent G k)
    (h₀ : HasFiniteGeometricAutomorphisms (Relative.retained (cartesianStableFamily G q) k))
    (e₀ : cartesianStableFamily F p ≅ kept (cartesianStableFamily G q) k h₀)
    {b₀ : Chart (cartesianStableFamily G q) k}
    {y₀ : Triple (kept (cartesianStableFamily G q) k h₀)}
    (z₀ : b₀.Upgrade h₀ y₀)

include hr in
theorem gauge_regular (p₀ : pt R ⟶ S) (q₀ : pt R ⟶ T)
    (hp : Spec.algebraMap L K ≫ (Spec.algebraMap R L ≫ p₀) = p)
    (hq : Spec.algebraMap L K ≫ (Spec.algebraMap R L ≫ q₀) = q)
    (z : Lˣ) (hz : Units.map (algebraMap L K).toMonoidHom z =
      gauge k h₀ (pulledFrame G q k r) e₀ (v.read q) (x.read p) z₀) :
    ∃ a : Rˣ, Units.map (algebraMap R L).toMonoidHom a = z := by
  apply Tests.unit_of_valuations (K := K)
  intro V hV
  let i : R →+* V := (algebraMap R K).codRestrict V.toSubring hV
  let _ : Algebra ℂ V := (i.comp (algebraMap ℂ R)).toAlgebra
  let m := Spec.map (CommRingCat.ofHom i)
  have hm : Spec.algebraMap V K ≫ m = Spec.algebraMap L K ≫ Spec.algebraMap R L := by
    unfold m Spec.algebraMap
    rw [← Spec.map_comp,← Spec.map_comp]
    have hmap : (algebraMap V K).comp i = (algebraMap L K).comp (algebraMap R L) :=
      IsScalarTower.algebraMap_eq R L K
    exact congrArg (fun f : R →+* K => Spec.map (CommRingCat.ofHom f)) hmap
  rw [hz]
  exact gauge_factors F G p q k hr x v r h₀ e₀ z₀ (m ≫ p₀) (m ≫ q₀)
    (by rw [← Category.assoc,hm,Category.assoc,hp])
    (by rw [← Category.assoc,hm,Category.assoc,hq])

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
