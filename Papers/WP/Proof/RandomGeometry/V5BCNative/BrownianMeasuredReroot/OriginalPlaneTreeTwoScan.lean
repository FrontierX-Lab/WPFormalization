import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBypassExchange

/-! Control at one requested height requires a fixed floor for the skipped subtrees. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

def Flat (t : Forest) (x s L b : ℤ) : Prop :=
  ∀ k : ℤ, L ≤ k → k ≤ s → scan t x s < k →
    L - b < floorLabel (limb t x s k) k

variable {t l r : Forest} {i : Fin 3} {x s L b : ℤ}

theorem Flat.right (h : Flat (.node i l r) x s L b) :
    Flat r x (next l (offspring x i) s) L b := by
  intro k hk hk' hc
  have ht := h k hk (hk'.trans (next_le l (offspring x i) s)) (by rwa [scan_node])
  rwa [limb, ite_eq_left hk'] at ht

theorem Flat.left (h : Flat (.node i l r) x s L b)
    (hy : offspring x i ≠ s) : Flat l (offspring x i) s L b := by
  intro k hk hk' hc
  have hn : next l (offspring x i) s < k := by rwa [next, ite_eq_right hy]
  have ht := h k hk hk' (by rw [scan_node]; exact lt_of_le_of_lt (scan_le _ _ _) hn)
  rwa [limb, ite_eq_right (not_le.mpr hn), ite_eq_right hy] at ht

theorem Flat.here (h : Flat (.node i l r) x s L b)
    (hy : offspring x i = s) (hs : L ≤ s) : L - b < floorLabel l (offspring x i) := by
  have hn : next l (offspring x i) s < s := by rw [next, ite_eq_left hy]; omega
  have ht := h s hs le_rfl (by rw [scan_node]; exact lt_of_le_of_lt (scan_le _ _ _) hn)
  rw [limb, ite_eq_right (not_le.mpr hn), ite_eq_left hy] at ht
  rwa [hy]

theorem Flat.floor (h : Flat t x s L b) (hx : s < x) (hb : 0 < b)
    (hc : L ≤ scan t x s) : L - b < floorLabel t x := by
  induction t generalizing x s with
  | nil => rw [scan] at hc; rw [floorLabel]; omega
  | node i l r ih₁ ih₂ =>
    rw [scan_node] at hc
    have hn := scan_le r x (next l (offspring x i) s)
    have hs := next_le l (offspring x i) s
    have hr := ih₂ h.right (by omega) hc
    rw [floorLabel]
    by_cases hy : offspring x i = s
    · have hl := h.here hy (by omega)
      omega
    · have hh : s < offspring x i := by unfold offspring at *; omega
      have hl := ih₁ (h.left hy) hh (by
        have ht := hc.trans hn
        rwa [next, ite_eq_right hy] at ht)
      omega

theorem Flat.past {k : ℤ} (h : Flat (.node i l r) x s L b)
    (hx : s < x) (hb : 0 < b) (hk : L ≤ k) (hn : k ≤ next l (offspring x i) s) :
    L - b < floorLabel l (offspring x i) := by
  have hs := next_le l (offspring x i) s
  by_cases hy : offspring x i = s
  · exact h.here hy (by omega)
  · rw [next, ite_eq_right hy] at hn
    have hh : s < offspring x i := by unfold offspring at *; omega
    exact (h.left hy).floor hh hb (hk.trans hn)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
