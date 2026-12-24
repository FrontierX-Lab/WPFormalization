import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRegularCoefficient

/-! Evaluation of the regular determinant cocycle on a comparison span. -/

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

theorem PowerFrame.unit_baseChange (b : PowerFrame F d r) (p : W ⟶ S)
    (w : Spec (CommRingCat.of R) ⟶ W) :
    (b.basis (w ≫ p)).unit ((b.baseChange p).basis w) (liftIso F p w) = 1 := by
  have h : (b.baseChange p).basis w = (b.basis (w ≫ p)).move (liftIso F p w) := rfl
  rw [h, SectionBasis.unit_move]

theorem TripleFrame.transition_baseChange (x : TripleFrame F) (p : W ⟶ S)
    (w : Spec (CommRingCat.of R) ⟶ W) :
    (x.read (w ≫ p)).transition ((x.baseChange p).read w) (liftIso F p w) = 1 := by
  simp only [read, Triple.transition, baseChange, PowerFrame.unit_baseChange,
    inv_one, one_pow, one_mul]

variable {V : Scheme.{0}} {U : StableMarkedCurveFamily V g n}

def along {p : W ⟶ S} {q : W ⟶ V} (a : cartesianStableFamily F p ≅ cartesianStableFamily U q)
    (w : Spec (CommRingCat.of R) ⟶ W) :
    cartesianStableFamily F (w ≫ p) ≅ cartesianStableFamily U (w ≫ q) :=
  liftIso F p w ≪≫ changedIso a w ≪≫ (liftIso U q w).symm

theorem TripleFrame.value_along (x : TripleFrame F) (y : TripleFrame U)
    {p : W ⟶ S} {q : W ⟶ V} (a : cartesianStableFamily F p ≅ cartesianStableFamily U q)
    (w : Spec (CommRingCat.of R) ⟶ W) :
    (x.baseChange p).value (y.baseChange q) a w =
      (x.read (w ≫ p)).transition (y.read (w ≫ q)) (along a w) := by
  rw [value, along, Triple.transition_comp _ ((x.baseChange p).read w),
    Triple.transition_comp _ ((y.baseChange q).read w),
    Triple.transition_inv, transition_baseChange, transition_baseChange,
    inv_one, one_mul, mul_one]

end WP.AlgebraicGeometry.MarkedCurves.Deligne
