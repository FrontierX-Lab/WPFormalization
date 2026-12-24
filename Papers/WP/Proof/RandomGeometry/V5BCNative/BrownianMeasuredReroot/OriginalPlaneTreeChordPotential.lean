import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDirectedChords

/-! Count the transitions between the two directions by a telescoping
indicator. A descent to the right and one to the left cannot cover the
same elementary edge. -/

noncomputable section
set_option autoImplicit false

open Finset

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint.Chord

variable (z f : ℕ → ℝ)

def Right (q i : ℕ) (r C : ℝ) : Prop :=
  ∃ t, i < t ∧ t ≤ q ∧ (∀ l, i ≤ l → l < t → z (l + 1) < z l) ∧
    f t - f i ≤ ((t : ℝ) - i) * r + if t = q then C else 0

def Left (p i : ℕ) (r C : ℝ) : Prop :=
  ∃ t, p ≤ t ∧ t < i ∧ (∀ l, t ≤ l → l < i → z l < z (l + 1)) ∧
    f i - f t ≤ ((i : ℝ) - t) * r + if t = p then C else 0

theorem directed {p q : ℕ} (hpq : p ≤ q) {r R C : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hC : 0 ≤ C) (cost : ℕ → ℝ) (hc : ∀ i, 0 ≤ cost i)
    (hstep : ∀ i, p ≤ i → i < q → f (i + 1) - f i ≤ R)
    (h : ∀ i, p ≤ i → i < q → Right z f q (i + 1) r C ∨
      Left z f p (i + 1) r C ∨ 1 ≤ cost i) :
    f q - f p ≤ 2 * ((q : ℝ) * r + (1 + ∑ i ∈ range q, cost i) * R + C) := by
  classical
  let U (i : ℕ) := if Right z f q i r C then (1 : ℝ) else 0
  let V (i : ℕ) := (U i + ∑ j ∈ range i, cost j) * R
  let W (i : ℕ) := (i : ℝ) * r + V i
  have he (i : ℕ) (hi : p ≤ i) (hi' : i < q) :
      U i ≤ U (i + 1) + cost i ∧
        (¬Right z f q i r C → ¬Left z f p (i + 1) r C → U i + 1 ≤ U (i + 1) + cost i) := by
    have hU : 0 ≤ U (i + 1) := by unfold U; split <;> norm_num
    have h₁ (hl : ¬Left z f p (i + 1) r C) : 1 ≤ U (i + 1) + cost i := by
      rcases h i hi hi' with hs | hs | hs
      · rw [show U (i + 1) = 1 from ite_eq_left hs]
        exact le_add_of_nonneg_right (hc _)
      · exact (hl hs).elim
      · exact hs.trans (le_add_of_nonneg_left hU)
    by_cases hri : Right z f q i r C
    · rw [show U i = 1 from ite_eq_left hri]
      refine ⟨h₁ ?_, fun hn => (hn hri).elim⟩
      obtain ⟨t, ht, _, hz, _⟩ := hri
      rintro ⟨u, _, hu, hz', _⟩
      exact (hz i le_rfl ht).not_ge (hz' i (by omega) (by omega)).le
    rw [show U i = 0 from ite_eq_right hri, zero_add]
    exact ⟨add_nonneg hU (hc _), fun _ => h₁⟩
  have hV {i t : ℕ} (hi : p ≤ i) (hit : i ≤ t) (ht : t ≤ q) : V i ≤ V t := by
    induction t, hit using Nat.le_induction with
    | base => exact le_rfl
    | succ t hit ih =>
      apply (ih (by omega)).trans
      unfold V
      rw [sum_range_succ]
      exact mul_le_mul_of_nonneg_right
        (by linarith only [(he t (hi.trans hit) ht).1]) hR
  have hW {i t : ℕ} (hi : p ≤ i) (hit : i ≤ t) (ht : t ≤ q) :
      ((t : ℝ) - i) * r ≤ W t - W i := by
    unfold W
    linarith only [hV hi hit ht]
  have h₁ : f q - f p ≤ 2 * (W q - W p + C) := by
    apply compare z f W hpq hC
    · intro i hi hi'
      exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hr)
        (hV hi (Nat.le_succ i) hi')
    intro i hi hi'
    by_cases hri : Right z f q i r C
    · obtain ⟨t, ht, ht', hz, hf⟩ := hri
      exact Or.inr (Or.inl ⟨t, ht, ht', hz,
        hf.trans (add_le_add_left (hW hi ht.le ht') _)⟩)
    by_cases hli : Left z f p (i + 1) r C
    · obtain ⟨t, ht, ht', hz, hf⟩ := hli
      exact Or.inr (Or.inr ⟨t, ht, by omega, fun l hl hl' => hz l hl (by omega),
        hf.trans (add_le_add_left (hW ht ht'.le hi') _)⟩)
    apply Or.inl
    apply (hstep i hi hi').trans
    have hh := mul_le_mul_of_nonneg_right ((he i hi hi').2 hri hli) hR
    unfold W V
    rw [sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith only [hh, hr]
  have hu : U q ≤ 1 := by unfold U; split <;> norm_num
  have hv : 0 ≤ U p := by unfold U; split <;> norm_num
  have hp : 0 ≤ W p := add_nonneg (mul_nonneg (Nat.cast_nonneg _) hr)
    (mul_nonneg (add_nonneg hv (sum_nonneg fun i _ => hc i)) hR)
  have hq : W q ≤ (q : ℝ) * r + (1 + ∑ i ∈ range q, cost i) * R :=
    add_le_add_right (mul_le_mul_of_nonneg_right (add_le_add_left hu _) hR) _
  linarith only [h₁, hp, hq]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint.Chord
