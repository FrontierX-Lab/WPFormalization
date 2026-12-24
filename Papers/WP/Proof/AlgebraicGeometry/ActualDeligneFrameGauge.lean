import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneChartCoefficient

/-! A change of the logarithmic frame is given by a regular unit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
variable {S W : Scheme.{0}} {g n d r : ℕ}


variable {F G H : StableMarkedCurveFamily S g n}

local notation "ground" => Spec (CommRingCat.of ℂ)

theorem read_identity [IsAffine S] (x y : TripleFrame F) (w : ground ⟶ S) :
    complexPointEval w (x.coefficient y (Iso.refl F)).val =
      ((x.read w).transition (y.read w) (Iso.refl _)).val := by
  have he : changedIso (Iso.refl F) w = Iso.refl (cartesianStableFamily F w) := by
    apply Iso.ext
    exact (cartesianStableFamilyFunctor w).map_id F
  rw [TripleFrame.value_eval, TripleFrame.value, he]

theorem Triple.gauge {U V : StableMarkedCurveFamily ground g n}
    (x x' : Triple U) (y y' : Triple V) (a : U ≅ V) :
    (x.transition y a).val * (x'.transition x (Iso.refl U)).val =
      (x'.transition y' a).val * (y'.transition y (Iso.refl V)).val := by
  rw [← Units.val_mul, ← Units.val_mul, mul_comm (x'.transition y' a),
    ← transition_comp, ← transition_comp, Iso.refl_trans, Iso.trans_refl]

end WP.AlgebraicGeometry.MarkedCurves.Deligne
