import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGateForce

/-! A pair of gates forces one of the two discrete metric drops. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}
variable {s t : ℕ → ℕ} {right : Bool} {a b E A T r L : ℕ} {z top : ℤ}
variable {q : Forest} {d D : ℤ} {S R : ℕ}

theorem gate_drop (c : FiniteLabelledContour V n) (w : Option V)
    (hl : Landing c.contour 0 low l) (hm : Landing c.contour 0 mid m)
    (hh : Landing c.contour 0 high h)
    (hu : z - S < low) (hd : low + B < mid) (hd' : mid + B < high) (hv : high < z + S)
    (hg : ∀ right : Bool, ∃ (r : ℕ) (top : ℤ), S + 2 ≤ r ∧
      (c.contour.pointedLabel w < z - 8 * r ∨ top < c.contour.pointedLabel w) ∧
      Gate c.contour n right z S r B top) :
    let D := c.contour.successorGraph.dist
    let a := fun i => some (c.contour.corner i)
    D (a m) (a l) + D (a l) w ≤ D (a m) w + B ∨
      D (a m) (a h) + D (a h) w ≤ D (a m) w + B := by
  exact Gates.cost hg hl hm hh hu (by omega) (by omega) hv

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
