import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBypassGrowth

/-! The path traced by first records is a genuine descending ray of the discrete graph. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} {c : FiniteLabelledContour V n} {i j k : Fin n}

def Records (c : FiniteLabelledContour V n) (H : ℕ) (η : ℕ → Option V) : Prop :=
  η 0 = origin c ∧ (∀ k < H, c.contour.Down (η k) (η (k + 1))) ∧
    ∀ k ≤ H, ∃ i, first c i ∧ z c i = -(k : ℤ) ∧ η k = some (c.vertex i)

theorem record_ray {H : ℕ} (h₀ : z c (start c) = 0) (hm : c.contour.minimum ≤ -(H : ℤ)) :
    ∃ η, Records c H η := by
  induction H with
  | zero =>
    have hf : first c (start c) := by intro i hi; have : i.val < 0 := hi; omega
    refine ⟨fun _ => origin c, rfl, fun _ h => by omega, ?_⟩
    intro k hk
    rw [Nat.eq_zero_of_le_zero hk]
    refine ⟨start c, hf, by simpa using h₀, ?_⟩
    change some (c.contour.corner (start c).val) = _
    rw [c.contour_corner_fin]
  | succ H ih =>
    obtain ⟨γ, hγ, hd, hf⟩ := ih (by omega)
    obtain ⟨j, hj, hz, he⟩ := hf H le_rfl
    obtain ⟨v, hv⟩ := c.contour.minimum_attained
    obtain ⟨k, rfl⟩ := c.visits v
    have hk : z c k = c.contour.minimum := hv
    obtain ⟨i, ht⟩ := target_exists_of_lower (show z c k < z c j by omega)
    have hi := (target_first hj ht).2
    have hl := target_level ht
    let η (u : ℕ) := if u ≤ H then γ u else some (c.vertex i)
    have hu (k : ℕ) (hk : k ≤ H) : η k = γ k := ite_eq_left hk
    have hs : η (H + 1) = some (c.vertex i) := ite_eq_right (by omega)
    refine ⟨η, (hu 0 (Nat.zero_le _)).trans hγ, ?_, ?_⟩
    · intro k hk'
      rcases (show k ≤ H by omega).eq_or_lt with rfl | h
      · rw [hs, hu _ le_rfl, he]
        have ht' : c.edgeTarget j = some (c.vertex i) := by simp [edgeTarget, ht]
        rw [← ht']
        exact c.down_edgeTarget j
      rw [hu _ h.le, hu _ h]
      exact hd k h
    intro k hk'
    rcases hk'.eq_or_lt with rfl | h
    · exact ⟨i, hi, by omega, hs⟩
    rw [hu _ (by omega)]
    exact hf _ (by omega)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
