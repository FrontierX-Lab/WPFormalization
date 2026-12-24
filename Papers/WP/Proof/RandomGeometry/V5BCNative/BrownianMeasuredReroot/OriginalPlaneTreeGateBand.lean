import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeGatePosition

/-! Both local boundaries exist and all labels up to the first exit are in range. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}
variable {s t : ℕ → ℕ} {right : Bool} {a b E A T r L : ℕ} {z top : ℤ}
variable {q : Forest} {d D : ℤ} {S R : ℕ}

theorem ReverseTree.boundaries (g : ReverseTree (16 * r) r B D q)
    (ht : Tracks C A (sites q d)) (hr : 0 < r) (hd : floorLabel q d + r ≤ d) :
    ∃ l R, Landing C A (floorLabel q d - 1 + r) l ∧
      Landing C (A + 2 * q.numNodes) (floorLabel q d - 1 + r) R := by
  have he : floorLabel q d - 1 + r < d := by omega
  obtain ⟨h₁, h₂⟩ := (ht.region _).endpoints he
  obtain ⟨j, _, _, hj⟩ := g.slot_floor ht (by omega)
  have hf : C.minimum ≤ floorLabel q d - 1 + r := by
    have hh := C.minimum_le (C.corner j)
    omega
  obtain ⟨l, hl⟩ := landing_exists hf h₁.le
  obtain ⟨R, hR⟩ := landing_exists hf h₂.le
  exact ⟨l, R, hl, hR⟩

theorem Flight.gate_ceiling (hf : Flight c.contour n m w low right P s t)
    (hd : Departure a b P L s t) (hm : Landing c.contour 0 mid m)
    (ho : Outside c.contour n a b right (z + S))
    (hb : b ≤ n) (hu : z - S < mid) (hv : mid < z + S)
    (hw : S + 2 ≤ r)
    (hl : ∀ j, a ≤ j → j ≤ b → z - 8 * r ≤ c.contour.label (c.contour.corner j))
    (ha : c.contour.label (c.contour.corner a) ≤ z + r)
    (hb' : c.contour.label (c.contour.corner b) ≤ z + r) :
    ∀ j ≤ L + 1, c.contour.label (c.contour.corner (s j)) ≤ z + 10 * r := by
  obtain ⟨h₁, h₂⟩ := hf.depart_high hd ha hb'
  intro j hj
  rcases hj.eq_or_lt with rfl | h
  · omega
  exact hf.ceiling hd hm ho hb (by omega) (by omega) (by omega) hl h₁ (by omega)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
