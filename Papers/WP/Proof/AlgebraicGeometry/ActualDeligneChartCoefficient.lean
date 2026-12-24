import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneComparisonFibre

/-! The determinant symbol has a regular invertible coefficient on every affine comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable
local notation "ground" => Spec (CommRingCat.of ℂ)
variable {S V W : Scheme.{0}} {g n : ℕ} {p : S ⟶ ground} {q : V ⟶ ground}
    {F : StableMarkedCurveFamily S g n} {G : StableMarkedCurveFamily V g n}
    (C : MarkedChartSpan p q F G W) (w : ground ⟶ W)

variable [IsAffine W] (x : TripleFrame F) (y : TripleFrame G)

def chartCoefficient : Γ(W, ⊤)ˣ :=
  (x.baseChange C.left).coefficient (y.baseChange C.right) (spanIso C)

theorem chart_eval {s : ground ⟶ S} {t : ground ⟶ V}
    (hs : w ≫ C.left = s) (ht : w ≫ C.right = t)
    (a : cartesianStableFamily F s ⟶ cartesianStableFamily G t)
    (z : (cartesianStableFamily F s).prestable.curve ⟶ C.curve)
    (hz : z ≫ C.projection = (cartesianStableFamily F s).prestable.projection ≫ w)
    (hl : z ≫ C.toLeft = pullback.fst F.prestable.projection s)
    (hr : z ≫ C.toRight = a.iso.hom ≫ pullback.fst G.prestable.projection t) :
    complexPointEval w (chartCoefficient C x y).val =
      ((x.read s).transition (y.read t) (asFamilyIso a)).val := by
  subst s t
  rw [chartCoefficient, TripleFrame.value_eval, TripleFrame.value_along,
    comparison_fibre C w a z hz hl hr]

end WP.AlgebraicGeometry.MarkedCurves.Deligne
