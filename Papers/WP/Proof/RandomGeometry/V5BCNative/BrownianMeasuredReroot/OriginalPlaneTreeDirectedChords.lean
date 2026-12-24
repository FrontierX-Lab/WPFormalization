import Mathlib

/-! A fixed ordered mesh can be used even when the ambient metric has
other geodesics. Split a scalar potential according to the direction of the
label change and apply the jump estimates in the appropriate direction. -/

noncomputable section
set_option autoImplicit false

open Finset

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint.Chord

variable {p q : ℕ} {C : ℝ}

private theorem forward (f : ℕ → ℝ) (hpq : p ≤ q) (hC : 0 ≤ C)
    (h : ∀ i, p ≤ i → i < q → ∃ t, i < t ∧ t ≤ q ∧ f t ≤ f i + if t = q then C else 0) :
    f q ≤ f p + C := by
  classical
  by_cases he : p = q
  · rw [he]
    exact le_add_of_nonneg_right hC
  let S := (Ico p q).filter fun i => f i ≤ f p
  have hn : S.Nonempty :=
    ⟨p, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, lt_of_le_of_ne hpq he⟩, le_rfl⟩⟩
  let i := S.max' hn
  obtain ⟨hi, hf⟩ := mem_filter.mp (show i ∈ S from S.max'_mem hn)
  obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
  obtain ⟨t, ht, htq, ht'⟩ := h i hi₁ hi₂
  rcases htq.eq_or_lt with rfl | htq
  · rw [ite_eq_left rfl] at ht'
    exact ht'.trans (add_le_add_left hf _)
  rw [ite_eq_right htq.ne, add_zero] at ht'
  exact (not_lt_of_ge (S.le_max' t (mem_filter.mpr
    ⟨mem_Ico.mpr ⟨hi₁.trans ht.le, htq⟩, ht'.trans hf⟩)) ht).elim

private theorem backward (f : ℕ → ℝ) (hpq : p ≤ q) (hC : 0 ≤ C)
    (h : ∀ i, p < i → i ≤ q → ∃ t, p ≤ t ∧ t < i ∧ f i ≤ f t + if t = p then C else 0) :
    f q ≤ f p + C := by
  classical
  by_cases he : p = q
  · rw [he]
    exact le_add_of_nonneg_right hC
  let S := (Ioc p q).filter fun i => f q ≤ f i
  have hn : S.Nonempty :=
    ⟨q, mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_ne hpq he, le_rfl⟩, le_rfl⟩⟩
  let i := S.min' hn
  obtain ⟨hi, hf⟩ := mem_filter.mp (show i ∈ S from S.min'_mem hn)
  obtain ⟨hi₁, hi₂⟩ := mem_Ioc.mp hi
  obtain ⟨t, hpt, ht, ht'⟩ := h i hi₁ hi₂
  rcases hpt.eq_or_lt with rfl | hpt
  · rw [ite_eq_left rfl] at ht'
    exact hf.trans ht'
  rw [ite_eq_right hpt.ne', add_zero] at ht'
  exact (not_lt_of_ge (S.min'_le t (mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨hpt, ht.le.trans hi₂⟩, hf.trans ht'⟩)) ht).elim

variable (z f : ℕ → ℝ)

private def down (n : ℕ) : ℝ := ∑ i ∈ range n, if z (i + 1) < z i then f (i + 1) - f i else 0

private theorem down_step (i : ℕ) :
    down z f (i + 1) - down z f i = if z (i + 1) < z i then f (i + 1) - f i else 0 := by
  rw [down, down, sum_range_succ, add_sub_cancel_left]

private theorem down_eq {i t : ℕ} (hit : i ≤ t)
    (h : ∀ l, i ≤ l → l < t → z (l + 1) < z l) :
    down z f t - down z f i = f t - f i := by
  induction t, hit using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have hb := ih (fun l hl hl' => h l hl (by omega))
    have hs := down_step z f t
    rw [ite_eq_left (h t ht (by omega))] at hs
    linarith only [hb, hs]

private theorem up_eq {i t : ℕ} (hit : i ≤ t)
    (h : ∀ l, i ≤ l → l < t → z l < z (l + 1)) :
    down z f t = down z f i := by
  induction t, hit using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    have hb := ih (fun l hl hl' => h l hl (by omega))
    have hs := down_step z f t
    rw [ite_eq_right (h t ht (by omega)).not_gt] at hs
    linarith only [hb, hs]

theorem compare (W : ℕ → ℝ) (hpq : p ≤ q) (hC : 0 ≤ C)
    (hw : ∀ i, p ≤ i → i < q → W i ≤ W (i + 1))
    (hf : ∀ i, p ≤ i → i < q → f (i + 1) - f i ≤ W (i + 1) - W i ∨
      (∃ t, i < t ∧ t ≤ q ∧ (∀ l, i ≤ l → l < t → z (l + 1) < z l) ∧
        f t - f i ≤ W t - W i + if t = q then C else 0) ∨
      (∃ t, p ≤ t ∧ t ≤ i ∧ (∀ l, t ≤ l → l ≤ i → z l < z (l + 1)) ∧
        f (i + 1) - f t ≤ W (i + 1) - W t + if t = p then C else 0)) :
    f q - f p ≤ 2 * (W q - W p + C) := by
  let P i := down z f i - W i
  let N i := f i - down z f i - W i
  have hP : P q ≤ P p + C := by
    apply forward P hpq hC
    intro i hi hi'
    obtain h | ⟨t, ht, ht', hz, he⟩ | ⟨t, _, ht, hz, _⟩ := hf i hi hi'
    · refine ⟨i + 1, by omega, hi', ?_⟩
      have hd := down_step z f i
      unfold P
      split_ifs at hd ⊢ <;> linarith only [hd, hw i hi hi', hC, h]
    · refine ⟨t, ht, ht', ?_⟩
      unfold P
      linarith only [down_eq z f ht.le hz, he]
    · refine ⟨i + 1, by omega, hi', ?_⟩
      have hd := down_step z f i
      rw [ite_eq_right (hz i ht le_rfl).not_gt] at hd
      unfold P
      split <;> linarith only [hd, hw i hi hi', hC]
  have hN : N q ≤ N p + C := by
    apply backward N hpq hC
    rintro (_ | i) hi hi'
    · omega
    have hi₁ : p ≤ i := by omega
    have hi₂ : i < q := by omega
    obtain h | ⟨t, ht, _, hz, _⟩ | ⟨t, ht, ht', hz, he⟩ := hf i hi₁ hi₂
    · refine ⟨i, hi₁, by omega, ?_⟩
      have hd := down_step z f i
      unfold N
      split_ifs at hd ⊢ <;> linarith only [hd, hw i hi₁ hi₂, hC, h]
    · refine ⟨i, hi₁, by omega, ?_⟩
      have hd := down_step z f i
      rw [ite_eq_left (hz i le_rfl ht)] at hd
      unfold N
      split <;> linarith only [hd, hw i hi₁ hi₂, hC]
    · refine ⟨t, ht, by omega, ?_⟩
      have hd := up_eq z f (show t ≤ i + 1 by omega) (fun l h₁ h₂ => hz l h₁ (by omega))
      unfold N
      linarith only [hd, he]
  unfold P at hP
  unfold N at hN
  linarith only [hP, hN]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint.Chord
