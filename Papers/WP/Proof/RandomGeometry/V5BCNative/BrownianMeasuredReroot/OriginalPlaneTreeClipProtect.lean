import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeClipAscent

/-! Protecting the entrance and interchanging the poles both preserve the depth window. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {K R T : ℕ} {D : ℤ} {ps : List ℤ} {v u : Forest}

theorem protect_band (ha : bandAscent K R D ps 0 u)
    (ht : (T : ℤ) + 2 ≤ K * (R : ℤ)) (hd : (K : ℤ) * R ≤ D) :
    bandAscent K R D ps 0 (protect T u) := by
  refine ⟨protect_ascent ha.1 ht, ?_⟩
  have hh := ha.2
  have hm : 0 ≤ 2 * (K : ℤ) * R := by positivity
  rw [protect, prepend, graft_floor, horizontal, prepend, graft_floor, horizontal, steps_floor,
    floorLabel]
  omega

theorem reversal_trim (h : Reversal v u) : floorLabel v 0 = floorLabel u 0 := by
  obtain ⟨m, hm, q, t, rfl, rfl, hs, _⟩ := h
  exact swap_floor hm q t hs

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
