import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeMongeAvoidance

/-! A path avoiding the charged interior vertices preserves the chosen face value. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}

theorem Potential.ordinary (h : Potential c p f y) (hn : n = 2 * m) (hv : Nat.card V = m + 1)
    (ht : c.target j = some i) (hj : j < i) (hc : Clear c f (vertex c i)) :
    y (j, false) = y (i, false) := by
  refine Eq.trans (h.last ht ?_) (h.corner hn hv hc (p.cornerTurn_vertex c i).symm).symm
  intro s hs hl
  by_contra he
  rw [earlier_rank hj] at hl
  rcases hc.2 _ _ rfl hs he with hf | hf
  · rw [earlier_rank (target_first hf hs).1] at hl
    have hlt : j < s := by omega
    have := hf j hlt
    have := target_level hs
    have := target_level ht
    omega
  · rw [later_rank hf] at hl
    omega

theorem Potential.follow (h : Potential c p f y) (hn : n = 2 * m) (hv : Nat.card V = m + 1)
    (hr : Route c l (vertex c i) (vertex c j)) (hl : plain c l)
    (hg : ∀ w, Occurs c l (vertex c i) (vertex c j) w → Clear c f w) :
    y (i, false) = y (j, false) := by
  induction l generalizing i with
  | nil =>
    have hc := hg _ hr.occurs_start
    rw [Route] at hr
    exact h.corner hn hv hc (Option.some.inj hr)
  | cons d l ih =>
    have hc := hg _ hr.occurs_start
    obtain ⟨k, ht, hk⟩ := hl d List.mem_cons_self
    have hp : plain c l := fun e he => hl e (List.mem_cons_of_mem _ he)
    have hg' (w : Option V) (ho : Occurs c l (c.dartVertex (dartFlip d)) (vertex c j) w) :
        Clear c f w := hg w (ho.prepend (by rw [Route] at hr; exact hr.1))
    rw [Route] at hr
    rcases d with ⟨a, b⟩
    have he : c.dartVertex (a, true) = vertex c k := by
      change (c.target a).map c.vertex = _
      rw [ht]
      rfl
    cases b
    · change vertex c a = _ ∧ Route c l (c.dartVertex (a, true)) _ at hr
      change ∀ w, Occurs c l (c.dartVertex (a, true)) _ w → _ at hg'
      rw [he] at hr hg'
      exact (h.corner hn hv hc (Option.some.inj hr.1.symm)).trans
        ((h.ordinary hn hv ht hk (hg' _ hr.2.occurs_start)).trans (ih hr.2 hp hg'))
    · change c.dartVertex (a, true) = _ ∧ Route c l (vertex c a) _ at hr
      rw [he] at hr
      exact (h.corner hn hv hc (Option.some.inj hr.1.symm)).trans
        ((h.ordinary hn hv ht hk (by rw [hr.1]; exact hc)).symm.trans (ih hr.2 hp hg'))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
