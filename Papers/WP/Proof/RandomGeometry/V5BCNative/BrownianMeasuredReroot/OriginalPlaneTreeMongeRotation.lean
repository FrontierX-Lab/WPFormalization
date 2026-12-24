import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisitTransfer

/-! Face values after the final possibly charged dart of a corner block. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n m : ℕ} {c : FiniteLabelledContour V n}
    {p : c.OppositeCornerPairing} {f y : Dart n → ℝ} {i j k a b : Fin n}
    {l q : List (Dart n)} {u v : Option V}

theorem Potential.last {j : Fin n} (h : Potential c p f y) (ht : c.target j = some i)
    (hf : ∀ s, c.target s = some i → incomingRank i j < incomingRank i s → f (s, false) = 0) :
    y (j, false) = y (p.cornerTurn c i, false) := by
  let S := Finset.univ.filter
    fun s => c.target s = some i ∧ incomingRank i j < incomingRank i s
  by_cases hn : S.Nonempty
  · obtain ⟨k, hk, hm⟩ := Finset.exists_min_image S (incomingRank i) hn
    obtain ⟨hk', hlt⟩ := (Finset.mem_filter.mp hk).2
    have hr := c.vertexRotation_incoming_to_consecutive p i j k ht hk' hlt
      (fun s ht' hb => hb.2.not_ge (hm s (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ht', hb.1⟩)))
    have hy := h.1 (j, true)
    rw [hr] at hy
    have he : y (k, false) = y (k, true) :=
      sub_eq_zero.mp ((h.2 (k, false)).trans (hf k hk' hlt))
    exact hy.symm.trans (he.symm.trans
      (Potential.last h hk' fun s hs hl => hf s hs (hlt.trans hl)))
  · have hr := c.vertexRotation_incoming_last_exits p i j ht (fun s hs =>
      le_of_not_gt fun hl => hn ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hl⟩⟩)
    have hy := h.1 (j, true)
    rw [hr] at hy
    exact hy.symm
termination_by n - (incomingRank i j).toNat
decreasing_by
  have h₁ : 0 ≤ incomingRank i j := Int.emod_nonneg _ (by have := i.isLt; omega)
  have h₂ : incomingRank i k < n := Int.emod_lt_of_pos _ (by have := i.isLt; omega)
  omega

theorem Potential.empty (h : Potential c p f y) (hf : f (i, false) = 0)
    (hg : ∀ s, c.target s = some i → f (s, false) = 0) :
    y (i, false) = y (p.cornerTurn c i, false) := by
  have hi := sub_eq_zero.mp ((h.2 (i, false)).trans hf)
  have hy := h.1 (i, false)
  let S := Finset.univ.filter fun s => c.target s = some i
  by_cases hn : S.Nonempty
  · obtain ⟨k, hk, hm⟩ := Finset.exists_min_image S (incomingRank i) hn
    have ht := (Finset.mem_filter.mp hk).2
    rw [c.vertexRotation_outgoing_to_first p i k ht
      (fun s hs => hm s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))] at hy
    have he : y (k, false) = y (k, true) := sub_eq_zero.mp ((h.2 (k, false)).trans (hg k ht))
    exact hi.trans (hy.symm.trans (he.symm.trans (h.last ht (fun s hs _ => hg s hs))))
  · rw [c.vertexRotation_outgoing_of_empty p i (fun s hs =>
        hn ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩)] at hy
    exact hi.trans hy.symm

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
