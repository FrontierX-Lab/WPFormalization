import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeChordPotential

/-! Round a contact anywhere on the fixed geodesic to a mesh vertex.
A long contact pays for the rounding cost over the edges that it spans.
If it overshoots the localized interval, only the endpoint modulus is used. -/

noncomputable section
set_option autoImplicit false

open Finset

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint.Chord

def Contact (z f : ℝ → ℝ) (a L : ℝ) (N i : ℕ) : Prop :=
  (∃ t : ℝ, (i : ℝ) + L + 1 ≤ t ∧ t ≤ N ∧
    z i - z t = (t - i) * a ∧ f t ≤ f i) ∨
  (∃ t : ℝ, 0 ≤ t ∧ t + L + 1 ≤ i ∧ z i - z t = (i - t) * a ∧ f i ≤ f t)

variable {z f : ℝ → ℝ} {p q N i : ℕ} {a L R C : ℝ}

private theorem right (ha : 0 < a) (hL : 0 < L) (hR : 0 ≤ R) (hi : i < q)
    (hz : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ N → |z v - z u| ≤ (v - u) * a)
    (hs : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ N → v - u ≤ 1 → |f v - f u| ≤ R)
    (he : ∀ t : ℝ, (q : ℝ) ≤ t → t ≤ N → f q - f t ≤ C)
    (h : ∃ t : ℝ, (i : ℝ) + L + 1 ≤ t ∧ t ≤ N ∧
      z i - z t = (t - i) * a ∧ f t ≤ f i) :
    Right (fun k => z k) (fun k => f k) q i (R / L) C := by
  obtain ⟨t, ht, htN, hzt, hft⟩ := h
  have ht₀ : 0 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) i]
  let j := min q ⌊t⌋₊
  have hjt : (j : ℝ) ≤ t :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le ht₀)
  have hjq : j ≤ q := min_le_left _ _
  have hij : i < j := by
    apply lt_min hi
    by_contra! hf
    linarith only [ht, hL, Nat.lt_floor_add_one t, Nat.cast_le (α := ℝ) |>.mpr hf]
  refine ⟨j, hij, hjq, ?_, ?_⟩
  · intro k hik hkj
    have h₁ : (i : ℝ) ≤ k := Nat.cast_le.mpr hik
    have h₂ : ((k + 1 : ℕ) : ℝ) ≤ t := (Nat.cast_le.mpr hkj).trans hjt
    have hl := (abs_le.mp (hz i k (Nat.cast_nonneg _) h₁
      (by push_cast at h₂; linarith only [h₂, htN]))).1
    have hu := (abs_le.mp (hz ((k + 1 : ℕ) : ℝ) t (Nat.cast_nonneg _) h₂ htN)).1
    dsimp only
    rw [Nat.cast_add, Nat.cast_one] at hu ⊢
    linarith only [hzt, hl, hu, ha]
  · split
    · next hj =>
      rw [hj]
      exact le_trans ((sub_le_sub_left hft _).trans (he t (by rwa [← hj]) htN))
        (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi.le))
          (div_nonneg hR hL.le)))
    · next hj =>
      have hfloor : j = ⌊t⌋₊ := min_eq_right (le_of_not_ge fun hq => hj (min_eq_left hq))
      have h₁ : t - (j : ℝ) ≤ 1 := by rw [hfloor]; linarith [Nat.lt_floor_add_one t]
      have h₂ : L ≤ (j : ℝ) - i := by linarith only [ht, h₁]
      have h₃ := (abs_le.mp (hs j t (Nat.cast_nonneg _) hjt htN h₁)).1
      rw [add_zero]
      exact le_trans (show f j - f i ≤ R by linarith only [hft, h₃])
        ((mul_div_cancel₀ R hL.ne').symm.le.trans (by
          exact mul_le_mul_of_nonneg_right h₂ (div_nonneg hR hL.le)))

private theorem left (ha : 0 < a) (hL : 0 < L) (hR : 0 ≤ R) (hi : p < i) (hiN : i ≤ N)
    (hz : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ N → |z v - z u| ≤ (v - u) * a)
    (hs : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ N → v - u ≤ 1 → |f v - f u| ≤ R)
    (he : ∀ t : ℝ, 0 ≤ t → t ≤ p → f t - f p ≤ C)
    (h : ∃ t : ℝ, 0 ≤ t ∧ t + L + 1 ≤ i ∧ z i - z t = (i - t) * a ∧ f i ≤ f t) :
    Left (fun k => z k) (fun k => f k) p i (R / L) C := by
  obtain ⟨t, ht₀, ht, hzt, hft⟩ := h
  let j := max p ⌈t⌉₊
  have htj : t ≤ (j : ℝ) := (Nat.le_ceil t).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hpj : p ≤ j := le_max_left _ _
  have hji : j < i := by
    apply max_lt hi
    by_contra! hf
    linarith only [ht, hL, Nat.ceil_lt_add_one ht₀, Nat.cast_le (α := ℝ) |>.mpr hf]
  refine ⟨j, hpj, hji, ?_, ?_⟩
  · intro k hjk hki
    have h₁ : t ≤ (k : ℝ) := htj.trans (Nat.cast_le.mpr hjk)
    have h₂ : ((k + 1 : ℕ) : ℝ) ≤ i := Nat.cast_le.mpr hki
    have hl := (abs_le.mp (hz t k ht₀ h₁
      (Nat.cast_le.mpr (hki.le.trans hiN)))).2
    have hu := (abs_le.mp (hz ((k + 1 : ℕ) : ℝ) i (Nat.cast_nonneg _) h₂
      (Nat.cast_le.mpr hiN))).2
    dsimp only
    rw [Nat.cast_add, Nat.cast_one] at hu ⊢
    linarith only [hzt, hl, hu, ha]
  · split
    · next hj =>
      rw [hj]
      exact le_trans ((sub_le_sub_right hft _).trans (he t ht₀ (by rwa [← hj])))
        (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi.le))
          (div_nonneg hR hL.le)))
    · next hj =>
      have hceil : j = ⌈t⌉₊ := max_eq_right (le_of_not_ge fun hp => hj (max_eq_left hp))
      have h₁ : (j : ℝ) - t ≤ 1 := by rw [hceil]; linarith [Nat.ceil_lt_add_one ht₀]
      have h₂ : L ≤ (i : ℝ) - j := by linarith only [ht, h₁]
      have h₃ := (abs_le.mp (hs t j ht₀ htj (Nat.cast_le.mpr (hji.le.trans hiN)) h₁)).1
      rw [add_zero]
      exact le_trans (show f i - f j ≤ R by linarith only [hft, h₃])
        ((mul_div_cancel₀ R hL.ne').symm.le.trans (by
          exact mul_le_mul_of_nonneg_right h₂ (div_nonneg hR hL.le)))

theorem contacts (hpq : p ≤ q) (hqn : q ≤ N)
    (ha : 0 < a) (hL : 0 < L) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hz : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ N → |z v - z u| ≤ (v - u) * a)
    (hs : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ N → v - u ≤ 1 → |f v - f u| ≤ R)
    (he : ∀ t : ℝ, (q : ℝ) ≤ t → t ≤ N → f q - f t ≤ C)
    (hb : ∀ t : ℝ, 0 ≤ t → t ≤ p → f t - f p ≤ C)
    (cost : ℕ → ℝ) (hc : ∀ i, 0 ≤ cost i)
    (h : ∀ i, p ≤ i → i < q → (i + 1 < q ∧ Contact z f a L N (i + 1)) ∨ 1 ≤ cost i) :
    f q - f p ≤ 2 * ((q : ℝ) * (R / L) + (1 + ∑ i ∈ range q, cost i) * R + C) := by
  apply directed (fun i => z i) (fun i => f i) hpq (div_nonneg hR hL.le) hR hC cost hc
  · intro i _ hi
    exact (abs_le.mp (hs i ((i + 1 : ℕ) : ℝ) (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.le_succ i)) (Nat.cast_le.mpr (le_trans hi hqn))
      (by push_cast; linarith))).2
  intro i hi hi'
  rcases h i hi hi' with ⟨ht, hx | hx⟩ | ht
  · exact Or.inl (right ha hL hR ht hz hs he hx)
  · exact Or.inr (Or.inl (left ha hL hR (by omega) (by omega) hz hs hb hx))
  exact Or.inr (Or.inr ht)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint.Chord
