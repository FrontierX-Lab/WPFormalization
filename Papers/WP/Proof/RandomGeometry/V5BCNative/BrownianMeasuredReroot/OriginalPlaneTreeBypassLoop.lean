import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBypassDescent

/-! Joining the two descending routes gives a winding-one loop at the shallow record. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} {c : FiniteLabelledContour V n} {i j k : Fin n}

theorem Outer.twist {cap level : ℤ} (h : Outer c.contour n level cap)
    (hf : first c i) (hi : z c i ≤ level) (hh : cap < z c (start c)) :
    ∃ N, Twists c (some (c.vertex i)) N ∧ (N : ℤ) ≤ 2 * (cap - z c i) := by
  obtain ⟨a, b, ha, hb, he, hx, hs⟩ := h.around hi hh
  have hz : z c a = z c b := congrArg c.label he
  obtain ⟨p, hp, hp', hp''⟩ := prefix_descent hf ha.le (hx.trans hh.le)
  obtain ⟨q, hq, hq', hq''⟩ := suffix_descent hf hb (by omega) hs
  rw [he] at hp
  refine ⟨(back p ++ q).length, Or.inr (Or.inr ⟨_, hp.reverse.append hq, le_rfl, ?_⟩), ?_⟩
  · rw [score_add, score_back, hp'', hq'']
    norm_num
  rw [List.length_append, back_length]
  omega

theorem first_twist (hf : first c i) :
    ∃ N, Twists c (some (c.vertex i)) N ∧ (N : ℤ) ≤ 2 * (z c (start c) - z c i) := by
  have hi : start c ≤ i := Nat.zero_le _
  obtain ⟨p, hp, hp', _⟩ := prefix_descent hf hi le_rfl
  have he : origin c = some (c.vertex (start c)) := by
    change some (c.contour.corner (start c).val) = _
    rw [c.contour_corner_fin]
  refine ⟨2 * p.length, Or.inl ?_, by omega⟩
  rw [he]
  exact Nat.mul_le_mul_left 2 (hp.reverse.dist_le.trans_eq (back_length p))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
