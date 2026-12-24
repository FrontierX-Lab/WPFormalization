import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeReverseBudget

/-! Extending a controlled scan to the first requested levels, and
attaching a new root with a single edge of increment zero. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def prepend (l t : Forest) : Forest := graft l 1 t .nil

theorem horizontal (x : ℤ) : offspring x 1 = x := by simp [offspring]

theorem prepend_inj (l : Forest) : Function.Injective (prepend l) := by
  induction l with
  | nil => intro a b h; simpa [prepend, graft] using h
  | node i u v _ ih =>
    intro a b h
    exact ih (BinaryTree.node.inj h).2.2

theorem prepend_weight (l t : Forest) :
    treeWeight (prepend l t) = treeWeight l * treeWeight t / 12 := by
  rw [prepend, graft_weight]
  simp [treeWeight, BinaryTree.numNodes]

theorem smooth_prepend {t l : Forest} {s L b : ℤ} (hs : s < 0)
    (ht : smoothScan t 0 (scan l 0 s) L b) (hl : smoothScan l 0 s L b) :
    smoothScan (prepend l t) 0 s L b := by
  have hn : (0 : ℤ) ≠ scan l 0 s := by have := scan_le l 0 s; omega
  intro k hk hk' hc
  rw [prepend, scan_graft, scan, horizontal, next, ite_eq_right hn] at hc
  rw [prepend, limb_graft _ _ _ _ _ _ _ hk']
  split
  next h =>
    rw [limb, horizontal, next, ite_eq_right hn, ite_eq_right (not_le.mpr hc), ite_eq_right hn]
    exact ht k hk h hc
  next h => exact hl k hk hk' (lt_of_not_ge h)

def protect (T : ℕ) (t : Forest) : Forest := prepend .nil (prepend (steps T) t)

theorem protect_inj (T : ℕ) : Function.Injective (protect T) :=
  (prepend_inj _).comp (prepend_inj _)

theorem protect_weight (T : ℕ) (t : Forest) :
    treeWeight (protect T t) = treeWeight (steps T) / 144 * treeWeight t := by
  rw [protect, prepend_weight, prepend_weight,
    show treeWeight .nil = 1 by simp [treeWeight, BinaryTree.numNodes]]
  ring

theorem protect_smooth {T : ℕ} {t : Forest} {L b : ℤ} (hb : 0 < b)
    (ht : smoothScan t 0 (-(T : ℤ) - 1) L b) :
    smoothScan (protect T t) 0 (-1) L b := by
  apply smooth_prepend (by norm_num)
  · rw [scan]
    apply smooth_prepend (by norm_num)
    · rw [show (-1 : ℤ) = 0 - 1 by omega, steps_scan, show (0 : ℤ) - 1 - T = -↑T - 1 by omega]
      exact ht
    · intro k _ _ _
      rw [show (-1 : ℤ) = 0 - 1 by omega, steps_limb, floorLabel]
      omega
  · intro k _ hk hc
    rw [scan] at hc
    omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
