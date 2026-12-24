import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGatePay

/-! The two sides may carry gates on different scales. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}
variable {s t : ℕ → ℕ} {right : Bool} {a b E A T r L : ℕ} {z top : ℤ}
variable {q : Forest} {d D : ℤ} {S R : ℕ}

def Gates (c : FiniteLabelledContour V n) (w : Option V) (z : ℤ) (S B : ℕ) : Prop :=
  ∀ right : Bool, ∃ (r : ℕ) (top : ℤ), S + 2 ≤ r ∧
    (c.contour.pointedLabel w < z - 8 * r ∨ top < c.contour.pointedLabel w) ∧
    Gate c.contour n right z S r B top

theorem Gates.cost (hg : Gates c w z S B)
    (hl : Landing c.contour 0 low l) (hm : Landing c.contour 0 mid m)
    (hh : Landing c.contour 0 high h)
    (hu : z - S < low) (hd : low ≤ mid) (hd' : mid ≤ high) (hv : high < z + S) :
    OnCost c.contour m w (clockVertex c.contour l) B ∨
      OnCost c.contour m w (clockVertex c.contour h) B := by
  by_contra! hn
  obtain ⟨b, P, s, t, hf⟩ := flight_of_avoids hm hl hd hn.1
  obtain ⟨r, top, hr, hw, hb⟩ := hg b
  have hs := hf.shuns hm hh hd' hv hn.2
  exact hn.1 (hb.force hf hm hl hd hu (hd'.trans_lt hv) hs hr hw)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
