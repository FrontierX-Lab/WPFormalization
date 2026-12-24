import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeExitDeparture

/-! Bound the distance from the center by the label floor on the correct contour arc. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}
variable {s t : ℕ → ℕ} {right : Bool} {a b E A T r L : ℕ} {z top : ℤ}

theorem clock_arc (C : CyclicLabelledContour V) {i j : ℕ} (hi : i ≤ j)
    (hh : ∀ k, i ≤ k → k ≤ j → u ≤ C.label (C.corner k)) :
    (C.successorGraph.dist (clockVertex C i) (clockVertex C j) : ℤ) ≤
      C.label (C.corner i) + C.label (C.corner j) - 2 * u + 2 := by
  have he := C.successorGraph_dist_le_arc i j hi (max C.minimum u) (le_max_left _ _)
    (fun k ha hb => max_le (C.minimum_le _) (hh _ ha hb))
  unfold clockVertex
  omega

theorem Landing.envelope (hm : Landing c.contour 0 mid m)
    (ho : Outside c.contour n a b right high)
    (hf : ∀ j, a ≤ j → j ≤ b → u ≤ c.contour.label (c.contour.corner j))
    (hu : u ≤ mid) (hh : u ≤ high)
    (ha : a ≤ i) (hb : i ≤ b) (he : b ≤ n) :
    (c.contour.successorGraph.dist (clockVertex c.contour m) (clockVertex c.contour i) : ℤ) ≤
      mid + c.contour.label (c.contour.corner i) - 2 * u + 2 := by
  have hx (j : ℕ) (hj : j ≤ m) : u ≤ c.contour.label (c.contour.corner j) := by
    rcases hj.eq_or_lt with rfl | h
    · rwa [hm.2.1]
    exact hu.trans (hm.2.2 _ (Nat.zero_le _) h).le
  unfold Outside at ho
  cases right
  · change ∀ j ≤ a, high ≤ c.contour.label (c.contour.corner j) at ho
    rcases le_total i m with h | h
    · have hv := clock_arc c.contour h (fun k _ hk => hx _ hk)
      rw [hm.2.1, SimpleGraph.dist_comm] at hv
      omega
    have hg (j : ℕ) (_ : m ≤ j) (hj : j ≤ i) : u ≤ c.contour.label (c.contour.corner j) := by
      rcases le_total j a with h | h
      · exact hh.trans (ho _ h)
      exact hf j h (hj.trans hb)
    have hv := clock_arc c.contour h hg
    rwa [hm.2.1] at hv
  change ∀ j, b ≤ j → j ≤ n → high ≤ c.contour.label (c.contour.corner j) at ho
  have hg (j : ℕ) (hj : i ≤ j) (hk : j ≤ m + n) :
      u ≤ c.contour.label (c.contour.corner j) := by
    rcases le_or_gt j b with h | h
    · exact hf _ (ha.trans hj) h
    rcases le_or_gt j n with h' | h'
    · exact hh.trans (ho _ h.le h')
    have hv := hx (j - n) (by omega)
    rwa [← corner_period c (j - n), Nat.sub_add_cancel h'.le] at hv
  have hv := clock_arc c.contour (show i ≤ m + n by omega) hg
  rw [clockVertex, clockVertex, corner_period c, hm.2.1, SimpleGraph.dist_comm] at hv
  unfold clockVertex
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
