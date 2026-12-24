import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShieldList

/-! The first and last low corners prevent a single edge from skipping
the protected interval. We may then use the obstruction for its interior. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann

open private select_indices from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallSlot
open private edge_lower from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallSlice

variable {V : Type} {c : CyclicLabelledContour V}
  {E a b l r N T : ℕ} {low high : ℤ}

theorem LowCrossing.no_skip {s t : ℕ → ℕ} (h : LowCrossing c E a b N low high s t)
    {k : ℕ} (hk : c.label (c.corner k) < low)
    {j : ℕ} (hj : j < N) (hl : t j ≤ k) (hr : k ≤ s (j + 1)) : False := by
  have he := (h.2.2.2 j hj).resolve_right fun hh => hh.1.not_ge (hl.trans hr)
  exact hk.not_ge (edge_lower he (h.2.2.1 (j + 1) hj).2.2.2.1 hl hr)

theorem Shield.extend (h : Shield c E a b l r low high T)
    (hab : a < b) (hlr : l ≤ r)
    (hl : ∃ i, a ≤ i ∧ i ≤ l ∧ c.label (c.corner i) < low)
    (hr : ∃ i, r ≤ i ∧ i ≤ b ∧ c.label (c.corner i) < low)
    (hp : ∀ i ≤ E, ∀ j ≤ E, c.corner i = c.corner j →
      c.label (c.corner i) ≤ high → (i ≤ a ↔ j ≤ a) ∧ (b ≤ i ↔ b ≤ j)) :
    Shield c E 0 E a b low high T := by
  intro N hN s t _ hc
  obtain ⟨p, hap, hpl, hlow⟩ := hl
  obtain ⟨q, hrq, hqb, hlow'⟩ := hr
  have hpr (j : ℕ) (hj : j ≤ N) : (s j ≤ a ↔ t j ≤ a) ∧ (b ≤ s j ↔ b ≤ t j) := by
    obtain ⟨hs, ht, he, _, hhi⟩ := hc.2.2.1 j hj
    exact hp _ hs _ ht he hhi
  obtain ⟨i, m, him, hm, hi, he, hmid⟩ := select_indices hc.1
    ((hpr N le_rfl).2.mpr hc.2.1) hab (fun j hj hf hg =>
      hc.no_skip hlow hj (((hpr j hj.le).1.mp hf).trans hap) (by omega))
  let D := m - (i + 1)
  let f (j : ℕ) := i + 1 + j
  have hD : D ≤ N := by unfold D; omega
  have hfm : f D = m := Nat.add_sub_of_le him
  have hf (j : ℕ) (hj : j ≤ D) : i < f j ∧ f j ≤ m := by unfold f; unfold D at hj; omega
  apply h D (hD.trans hN) (s ∘ f) (t ∘ f)
  · intro j hj
    obtain ⟨hu, hv⟩ := hmid _ (hf j hj).1 (hf j hj).2
    obtain ⟨h₁, h₂⟩ := hpr _ ((hf j hj).2.trans hm.le)
    exact ⟨hu.le, hv.le, le_of_not_ge fun h => hu.not_ge (h₁.mpr h),
      le_of_not_ge fun h => hv.not_ge (h₂.mpr h)⟩
  refine ⟨?_, ?_, fun j hj => hc.2.2.1 _ ((hf j hj).2.trans hm.le),
    fun j hj => hc.2.2.2 _ ((hf j hj.le).2.trans_lt hm)⟩
  · change s (i + 1) ≤ l
    exact le_of_not_ge fun hh => hc.no_skip hlow (show i < N by omega)
      (((hpr i (by omega)).1.mp hi).trans hap) (hpl.trans hh)
  rw [Function.comp_apply, hfm]
  exact le_of_not_ge fun hh => hc.no_skip hlow' hm (hh.trans hrq) (hqb.trans he)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
