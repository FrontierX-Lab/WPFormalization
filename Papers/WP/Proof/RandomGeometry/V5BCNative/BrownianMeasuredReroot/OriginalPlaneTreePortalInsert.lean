import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortalParent

/-! A planted stopping trial produces the contour barrier with its marked low corner. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

open Flux Visibility

variable {V : Type} {C : CyclicLabelledContour V} {a b E A T : ℕ}
  {l t r : Forest} {i : Fin 3} {x y d : ℤ} {right : Bool}
variable {p q s u B : ℕ} {H z w : ℤ} {v : Forest}

theorem success.gate (h : success right y (boundedScreen B s u H) t)
    (hp : Piece C a b (32 * y + (z + s)) t)
    (hr : Leading C E right (z + s) a b) (he : b ≤ E) (hs : Entire C E a b)
    (hy : 0 < y) (hu : (u : ℤ) = 64 * y)
    (hd : deep right w s (32 * y) t) (hz : 0 ≤ w) (hzy : w ≤ y)
    (h₀ : (s : ℤ) ≤ y) (h₁ : 5000000 * y ≤ H) :
    Gate C E right z s u B (z + s + H) := by
  unfold success at h
  obtain ⟨A, T, x, v, hx, hv, ha, hi⟩ := h.opening hp hr he hy hu hd hz hzy
  obtain ⟨hl, ht⟩ := hi (by unfold shelf; omega)
  have hh := h.bounds hy hu h₁
  have hb := screened_band hx
  have hd' : x + (z + s) - z + 4 * u = x + s + 4 * u := by omega
  obtain ⟨_, _, _, hk, ⟨j, hj, hj', hm, hlow⟩, hcross, hhold⟩ := ha
  obtain ⟨hsize, hv₁, hv₂⟩ := hv
  subst T
  refine ⟨a, b, A, v, x + (z + s), ?_⟩
  dsimp only
  rw [hd', floor_shift]
  refine ⟨hx.1, hx.2.1, he, hl, ht, ?_, ?_, ?_, hr, ?_, ?_,
    ⟨j, hj, hj', hm, by omega⟩, hv₁, hv₂, hcross, hhold, by omega, by omega,
    hx.2.2.2⟩
  · rw [hp.ends.1]
    omega
  · rw [← hp.ends.2, hp.ends.1]
    omega
  · intro m n hm hm' hn hmn h_out
    have := hs m n hm hm' hn hmn
    omega
  · intro k hk hk'
    have := hh.lookup hp hk hk'
    omega
  · intro k hleft hright hside
    have := hk k hleft hright hside
    omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
