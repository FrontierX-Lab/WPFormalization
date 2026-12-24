import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpanCompare

/-! Index the two distinguished records by distance from the lower pole. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} {c : FiniteLabelledContour V n} {i j k : Fin n}
    {x y : Option V} {p : List (Dart n)} {r : ℝ} {L : ℤ}
variable {H Q B : ℕ}

def AtHeight (c : FiniteLabelledContour V n) (i : Fin n) (H : ℕ) : Prop :=
  first c i ∧ z c i = c.contour.pointedLabel none + H

theorem first_at_height (h₀ : z c (start c) = 0)
    (h : 0 < H) (hh : c.contour.minimum ≤ -(H : ℤ)) :
    ∃ i, AtHeight c i H := by
  let m := (-c.contour.minimum).toNat
  have hm : (m : ℤ) = -c.contour.minimum := Int.toNat_of_nonneg (by omega)
  obtain ⟨γ, _, _, hf⟩ := record_ray h₀ (H := m) (by omega)
  obtain ⟨i, hi, hz, _⟩ := hf (m + 1 - H) (by omega)
  exact ⟨i, hi, by rw [CyclicLabelledContour.pointedLabel]; omega⟩

theorem ReverseGrowth.records (hg : ReverseGrowth c H Q B) (h₀ : z c (start c) = 0)
    (h : 0 < Q) (hq : Q ≤ H) (hh : c.contour.minimum ≤ -(H : ℤ))
    (hi : AtHeight c i H) (hj : AtHeight c j Q) :
    Growth c (vertex c i) (vertex c j) (2 * (H - Q)) B := by
  let m := (-c.contour.minimum).toNat
  have hm : (m : ℤ) = -c.contour.minimum := Int.toNat_of_nonneg (by omega)
  obtain ⟨η, he, hd, hf⟩ := record_ray h₀ (H := m) (by omega)
  let γ (k : ℕ) := if k ≤ m then η k else none
  have hγ (k : ℕ) (hk : k ≤ m) : γ k = η k := ite_eq_left hk
  have hγ' : γ (m + 1) = none := ite_eq_right (by omega)
  have hdown (k : ℕ) (hk : k < m + 1) : c.contour.Down (γ k) (γ (k + 1)) := by
    rcases (show k ≤ m by omega).eq_or_lt with rfl | hlt
    · obtain ⟨a, _, hz, ha⟩ := hf _ le_rfl
      rw [hγ _ le_rfl, hγ', ha]
      change z c a = c.contour.minimum
      omega
    rw [hγ _ hlt.le, hγ _ hlt]
    exact hd k hlt
  have hs (u : Fin n) (N : ℕ) (hu : AtHeight c u N) (hN : 0 < N) :
      γ (m + 1 - N) = vertex c u := by
    obtain ⟨a, ha, hz, hl⟩ := hf (m + 1 - N) (by omega)
    obtain ⟨h₁, h₂⟩ := hu
    rw [CyclicLabelledContour.pointedLabel] at h₂
    have hv := first_le_start h₁
    rw [hγ _ (by omega), hl, first_unique ha h₁ (by omega)]
    rfl
  have hu := (hg _ γ ((hγ 0 (Nat.zero_le _)).trans he) hγ' hdown).2
  rwa [hs _ H hi (by omega), hs _ Q hj h] at hu

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
