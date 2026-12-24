import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneOpenLogarithmicPairing

/-! An affine family with universal power columns has functorial bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
variable {S W : Scheme.{0}} {g n d r : ℕ}

def baseColumns (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (u : Fin r → ringOf F)
    {T : Type} [CommRing T] (v : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)) :
    Fin r → ringOf (cartesianStableFamily F v) :=
  fun i => pull F v (u i)

theorem baseColumns_val (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (u : Fin r → ringOf F) (v : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (i : Fin r) : baseColumns F u v i = pull F v (u i) := rfl

theorem baseColumns_natural (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (u : Fin r → ringOf F)
    {T D : Type} [CommRing T] [CommRing D]
    (v : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R))
    (w : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of T)) (i : Fin r) :
    pull (cartesianStableFamily F v) w (baseColumns F u v i) =
      forward (direct F v w) (baseColumns F u (w ≫ v) i) := by
  rw [baseColumns_val, baseColumns_val]
  exact pull_twice F v w (u i)

def frameOfPulls (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (d : ℕ)
    (u : Fin r → ringOf F)
    (h : ∀ {T : Type} [CommRing T]
      (v : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)),
      GivesBasis (cartesianStableFamily F v) d (fun i => pull F v (u i))) :
    PowerFrame F d r where
  val := @baseColumns _ _ _ _ _ F u
  valid v := by
    unfold baseColumns
    exact h v
  natural := @baseColumns_natural _ _ _ _ _ F u

end WP.AlgebraicGeometry.MarkedCurves.Deligne
