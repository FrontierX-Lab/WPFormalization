import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSplitMinor
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSymbolWeight

/-! An ordered pair of polynomial determinants for a single moving equation.
Only their common scaling depends on the chosen complementary columns. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

variable {d' r' w y u e : ℕ} {C : Cut F a k}
    {x : SectionBasis F d r} {x' : SectionBasis F d' r'}
    (B : SectionBasis F 5 s) (B' : SectionBasis F 6 t) (A : SectionBasis F 8 u)
    (z : SectionBasis F e w) (v v' : Fin k → ringOf F)

variable {D : Cut F 3 l} {E : Cut F 2 y}

/-- The first quotient is multiplied by the cubic auxiliary section, the
second by the quadratic. The two resulting matrices have the same target. -/
def numerator (x' : SectionBasis F d' r') (c f : ringOf F) :=
  volume A (augmented c z (fun j => f * v j)) * volume B' (augmented c x' v')

def denominator (x : SectionBasis F d r) (c f : ringOf F) :=
  volume A (augmented c z (fun j => f * v' j)) * volume B (augmented c x v)

variable [Nontrivial R] (p : Columns C x 5) (q : Columns C x' 6)
    (hv : ∀ i, v i ∈ actualStablePowerPiece F 5)
    (hv' : ∀ i, v' i ∈ actualStablePowerPiece F 6)
    (h : Columns C z 8)

include hv hv' p q h in
theorem blocks (i : Apart C D) (j : Apart C E) :
    ((q.frame.unit B' (Iso.refl F) / p.frame.unit B (Iso.refl F) *
        (i.right.unit / j.right.unit) : Rˣ) : R) *
      denominator B A z v v' x C.eqn E.eqn =
        numerator B' A z v v' x' C.eqn D.eqn := by
  let c := q.frame.unit B' (Iso.refl F) / p.frame.unit B (Iso.refl F) *
    (i.right.unit / j.right.unit)
  have hu : c * j.right.unit * p.frame.unit B (Iso.refl F) =
      i.right.unit * q.frame.unit B' (Iso.refl F) := by
    dsimp [c]
    rw [mul_assoc (_ / _ : Rˣ) (_ / _ : Rˣ), div_mul_cancel,
      mul_right_comm, div_mul_cancel, mul_comm]
  have hr := congrArg Units.val hu
  change (c : R) * along E C * (p.frame.unit B (Iso.refl F) : R) =
      along D C * (q.frame.unit B' (Iso.refl F) : R) at hr
  rw [denominator, numerator, minor p B v hv, minor q B' v' hv',
    minor_up h A v hv (D := D) rfl, minor_up h A v' hv' (D := E) rfl]
  calc
    _ = ((c : R) * along E C * (p.frame.unit B (Iso.refl F) : R)) *
        ((h.frame.unit A (Iso.refl F) : R) * (values C v).det * (values C v').det) := by
      dsimp [c]
      ac_rfl
    _ = _ := by rw [hr]; ac_rfl

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
