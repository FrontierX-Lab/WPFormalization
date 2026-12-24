import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSeamPair

/-! A wrapped dart starts on the suffix side and ends at a record on the prefix side. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N M : ℕ} {c : FiniteLabelledContour V n} {low high : ℤ}
    {i j : Fin n} {r : ℝ}

theorem first_side (hf : first c i) (hl : low ≤ z c i) :
    Side c.contour n low false (some (c.vertex i)) := by
  refine ⟨i.val, i.isLt.le, by rw [c.contour_corner_fin], ?_⟩
  change ∀ j ≤ i.val, low ≤ c.contour.label (c.contour.corner j)
  intro j hj
  rcases hj.eq_or_lt with rfl | h
  · rwa [z_eq]
  let k : Fin n := ⟨j, h.trans i.isLt⟩
  have hv : k < i := h
  exact (hl.trans (hf k hv).le).trans_eq (z_eq c k).symm

theorem wrapped_side (ht : c.target j = some i) (hij : i < j)
    (hl : low ≤ z c j) (hh : low ≤ z c (start c)) :
    Side c.contour n low true (some (c.vertex j)) := by
  refine ⟨j.val, j.isLt.le, by rw [c.contour_corner_fin], ?_⟩
  change ∀ k, j.val ≤ k → k ≤ n → low ≤ c.contour.label (c.contour.corner k)
  intro k hj hk
  rcases hj.eq_or_lt with rfl | hj
  · rwa [z_eq]
  rcases hk.eq_or_lt with heq | hk
  · subst k
    have he : c.contour.corner n = c.contour.corner 0 := by
      have hh : c.contour.corner (0 + n) = c.contour.corner 0 := c.contour.periodic 0
      rwa [Nat.zero_add] at hh
    rw [he]
    exact hh.trans_eq (z_eq c (start c)).symm
  have hs := ((target_order ht).resolve_left (fun h => hij.not_ge h.1.le)).2
  exact hl.trans (((z_eq c j).symm.le).trans (hs.2.2 k hj (by omega)))

theorem layer_of_target (ht : c.target j = some i) (hh : z c j ≤ z c (start c)) :
    j ∈ layers c (z c (start c)) ↔ i < j := by
  rw [mem_layers, and_iff_left hh]
  constructor
  · rintro ⟨k, he, hk⟩
    rw [Option.some.inj (ht.symm.trans he)]
    exact hk
  exact fun h => ⟨i, ht, h⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
