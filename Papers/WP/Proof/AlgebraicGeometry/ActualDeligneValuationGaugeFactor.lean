import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationUnit
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneValuationUnitDescent

/-! A factorization of the generic point through a valuation ring suffices. -/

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

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Algebra ℂ V]
    {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] [IsAlgClosed K]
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
theorem gauge_factors (p₀ : pt V ⟶ S) (q₀ : pt V ⟶ T)
    (hp : Spec.algebraMap V K ≫ p₀ = p) (hq : Spec.algebraMap V K ≫ q₀ = q) :
    ∃ w : Vˣ, Units.map (algebraMap V K).toMonoidHom w =
      gauge k h₀ (pulledFrame G q k r) e₀ (v.read q) (x.read p) z₀ := by
  subst p q
  exact gauge_unit F G p₀ q₀ k hr x v r h₀ e₀ z₀

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
