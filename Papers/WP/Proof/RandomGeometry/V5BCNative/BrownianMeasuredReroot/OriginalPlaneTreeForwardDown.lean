import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeForwardRoute
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTrapRule

/-! Endpoints of arbitrary directed walks from the root admit a
representative entirely within the first turn of the contour. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open private periodic_corner from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeConeVisit

variable {V : Type} {c : CyclicLabelledContour V}
  {N : ℕ} {u v : V}

theorem Forward.down (h : Forward c N u) (hd : c.Down (some u) (some v)) :
    Forward c (N + 1) v := by
  obtain ⟨i, j, hi, hj, hij, hz, hm⟩ := hd
  let L := c.size * (j / c.size)
  let b := j % c.size
  have hb : b < c.size := Nat.mod_lt j c.size_pos
  have he : b + L = j := Nat.mod_add_div _ _
  have hp (k : ℕ) : c.corner (k + L) = c.corner k := periodic_corner c k _
  have hv : c.corner b = v := by rw [← hp b, he, hj]
  rw [← hv]
  by_cases hlo : L ≤ i
  · have hu : c.corner (i - L) = u := by rw [← hp _, Nat.sub_add_cancel hlo, hi]
    rw [← hu] at h
    refine h.extend ⟨by omega, by rw [hu, hv, hz], ?_⟩ hb.le
    intro k hlo' hhi'
    rw [hu, ← hp k]
    exact hm _ (by omega) (by omega)
  obtain ⟨s, t, hs, h₀, ht⟩ := h
  have hh := hs.label (le_refl N)
  rw [(hs.1 N le_rfl).2.2, ht, h₀] at hh
  refine forward_first c hb.le (by rw [hv]; omega) ?_
  intro k hk
  have ht' := hm (k + L) (by omega) (by omega)
  rw [hp] at ht'
  rw [hv]
  omega

theorem forward_down (γ : ℕ → Option V) (h₀ : γ 0 = some (c.corner 0))
    (hd : ∀ k < N, c.Down (γ k) (γ (k + 1))) (hv : γ N = some v) :
    Forward c N v := by
  induction N generalizing v with
  | zero =>
    rw [Option.some.inj (hv.symm.trans h₀)]
    exact Forward.start c
  | succ n ih =>
    have h := hd n (Nat.lt_succ_self n)
    rw [hv] at h
    cases he : γ n with
    | none =>
      rw [he] at h
      exact False.elim h
    | some u =>
      rw [he] at h
      exact (ih (fun k hk => hd k (by omega)) he).down h

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
