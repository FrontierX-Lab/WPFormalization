import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFrontGate

/-! First visits outside the tested band are reached by exact descent from the exterior. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}

theorem corner_period (c : FiniteLabelledContour V n) (i : ℕ) :
    c.contour.corner (i + n) = c.contour.corner i := c.contour.periodic _

theorem Landing.lt_period (h : Landing c.contour 0 u i) : i < n := by
  by_contra! hi
  have := c.size_pos
  have he := h.2.2 (i - n) (Nat.zero_le _) (by omega)
  rw [← corner_period c (i - n), Nat.sub_add_cancel hi, h.2.1] at he
  omega

theorem Landing.prefix (h : Landing C 0 u i) (hj : ∀ k ≤ j, u < C.label (C.corner k)) :
    Landing C j u i := by
  have hi : j ≤ i := by
    by_contra! he
    exact (hj i he.le).ne h.2.1.symm
  exact ⟨hi, h.2.1, fun k _ => h.2.2 k (Nat.zero_le _)⟩

theorem Landing.suffix (h : Landing c.contour 0 u i) (hj : j ≤ n)
    (hh : ∀ k, j ≤ k → k ≤ n → u < c.contour.label (c.contour.corner k)) :
    Landing c.contour j u (i + n) := by
  refine ⟨by omega, ?_, ?_⟩
  · rw [corner_period c, h.2.1]
  intro k hk ht
  rcases le_or_gt k n with h₁ | h₁
  · exact hh _ hk h₁
  have he := h.2.2 (k - n) (Nat.zero_le _) (by omega)
  rwa [← corner_period c (k - n), Nat.sub_add_cancel h₁.le] at he

theorem Exterior.distance (he : Exterior c.contour n u (c.contour.corner j))
    (hh : Landing c.contour 0 high h) (hu : high < u) :
    (c.contour.successorGraph.dist (some (c.contour.corner j)) (some (c.contour.corner h)) : ℤ)
      ≤ c.contour.label (c.contour.corner j) - high := by
  obtain ⟨i, hi, h₁, hd⟩ := he
  rw [← h₁]
  have hs : Landing c.contour i (c.contour.label (c.contour.corner i)) i :=
    ⟨le_rfl, rfl, fun _ hy hz => (hz.not_ge hy).elim⟩
  rcases hd with hl | hr
  · have hp := hh.prefix (fun k hk => hu.trans_le (hl k hk))
    exact hs.down hp hp.1
  have hp := hh.suffix hi (fun k h₁ h₂ => hu.trans_le (hr k h₁ h₂))
  have := hs.down hp hp.1
  rwa [corner_period c] at this

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
