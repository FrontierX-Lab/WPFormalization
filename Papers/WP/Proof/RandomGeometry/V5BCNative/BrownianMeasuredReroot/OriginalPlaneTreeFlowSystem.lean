import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFlowEquilibrium

/-! Summing a face difference over the initial part of a corner's
incoming block cancels all intermediate faces. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} (c : FiniteLabelledContour V n)

def before (i j : Fin n) :=
  Finset.univ.filter fun k => c.target k = some i ∧ incomingRank i k < incomingRank i j

theorem mem_before {i j k : Fin n} :
    k ∈ before c i j ↔ c.target k = some i ∧ incomingRank i k < incomingRank i j := by
  simp [before]

private theorem rank_nonneg (i j : Fin n) : 0 ≤ incomingRank i j := by
  unfold incomingRank
  exact Int.emod_nonneg _ (by have := i.isLt; omega)

variable {c} {p : c.OppositeCornerPairing} {f y : Dart n → ℝ}

theorem Potential.block (h : Potential c p f y) {i j : Fin n} (hj : c.target j = some i) :
    (∑ k ∈ before c i j, f (k, false)) = y (j, true) - y (i, true) := by
  by_cases hs : (before c i j).Nonempty
  · obtain ⟨k, hk, hm⟩ := Finset.exists_max_image _ (incomingRank i) hs
    obtain ⟨hk', hlt⟩ := (mem_before c).mp hk
    have hr := c.vertexRotation_incoming_to_consecutive p i k j hk' hj hlt
      (fun s ht hb => hb.1.not_ge (hm s ((mem_before c).mpr ⟨ht, hb.2⟩)))
    have hy := h.1 (k, true)
    rw [hr] at hy
    change y (j, true) = y (k, false) at hy
    have he : before c i j = insert k (before c i k) := by
      ext s
      rw [Finset.mem_insert, mem_before, mem_before]
      constructor
      · intro ha
        rcases lt_or_eq_of_le (hm s ((mem_before c).mpr ha)) with h₁ | h₂
        · exact Or.inr ⟨ha.1, h₁⟩
        · exact Or.inl (incomingRank_injective i h₂)
      · rintro (rfl | ⟨ht, h₁⟩)
        · exact ⟨hk', hlt⟩
        · exact ⟨ht, h₁.trans hlt⟩
    have hi := Potential.block h hk'
    have hc : y (k, false) - y (k, true) = f (k, false) := h.2 _
    rw [he, Finset.sum_insert (by simp [mem_before]), hi]
    linarith only [hy, hc]
  · have hj' := c.vertexRotation_outgoing_to_first p i j hj (by
      intro s ht
      exact le_of_not_gt fun hv => hs ⟨s, (mem_before c).mpr ⟨ht, hv⟩⟩)
    have he := h.1 (i, false)
    rw [hj'] at he
    rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty, he]
    exact (sub_self _).symm
termination_by (incomingRank i j).toNat
decreasing_by have := rank_nonneg i k; omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
