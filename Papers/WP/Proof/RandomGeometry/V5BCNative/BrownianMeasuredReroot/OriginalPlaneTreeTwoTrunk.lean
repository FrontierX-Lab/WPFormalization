import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTwoSum

/-! Adding a fixed entrance preserves a common lower threshold for skipped subtrees. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux

theorem flat_prepend {t l : Forest} {s L b : ℤ} (hs : s < 0)
    (ht : Flat t 0 (scan l 0 s) L b) (hl : Flat l 0 s L b) :
    Flat (prepend l t) 0 s L b := by
  have hn : (0 : ℤ) ≠ scan l 0 s := by have := scan_le l 0 s; omega
  intro k hk hk' hc
  rw [prepend, scan_graft, scan, horizontal, next, ite_eq_right hn] at hc
  rw [prepend, limb_graft _ _ _ _ _ _ _ hk']
  split
  next h =>
    rw [limb, horizontal, next, ite_eq_right hn, ite_eq_right (not_le.mpr hc), ite_eq_right hn]
    exact ht k hk h hc
  next h => exact hl k hk hk' (lt_of_not_ge h)

theorem protect_flat {T : ℕ} {t : Forest} {L b : ℤ} (hb : 0 < b)
    (ht : Flat t 0 (-(T : ℤ) - 1) L b) :
    Flat (protect T t) 0 (-1) L b := by
  apply flat_prepend (by norm_num)
  · rw [scan]
    apply flat_prepend (by norm_num)
    · rw [show (-1 : ℤ) = 0 - 1 by omega, steps_scan, show (0 : ℤ) - 1 - T = -↑T - 1 by omega]
      exact ht
    · intro k hk _ _
      rw [show (-1 : ℤ) = 0 - 1 by omega, steps_limb, floorLabel]
      omega
  · intro k _ hk hc
    rw [scan] at hc
    omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
