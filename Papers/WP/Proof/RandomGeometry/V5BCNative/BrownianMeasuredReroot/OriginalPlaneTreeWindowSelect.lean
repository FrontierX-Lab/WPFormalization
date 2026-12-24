import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWindowScore

/-! Preserve geometric decay for all fixed localizations and scales on
one sequence, including after any further extraction. -/

noncomputable section
set_option autoImplicit false
open Finset Filter
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
open Window

theorem window_select_of (C : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hC : ∀ᶠ N in atTop, ∀ m ∈ C N, N ≤ m) (hw : ∀ N m, 0 ≤ w N m)
    (hw' : ∀ᶠ N in atTop, 1 ≤ ∑ m ∈ C N, w N m)
    (P : ℕ → ℕ → ℕ → ℕ → ℝ) (hP : ∀ m a k j, 0 ≤ P m a k j)
    (havg : ∀ a k, ∃ K r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ᶠ j : ℕ in atTop, ∀ᶠ N in atTop, ∑ m ∈ C N, w N m * P m a k j ≤ K * r ^ j) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ a k, ∃ K d : ℝ, 0 ≤ d ∧ d < 1 ∧
      ∀ᶠ j : ℕ in atTop, ∀ᶠ n in atTop, P (φ n) a k j ≤ K * d ^ j := by
  choose K r hr hr' h using havg
  choose q d H hq hq' hd hd' hH hc using
    fun a k => split_ratio (K := K a k) (baseWeight_pos a k) (hr a k) (hr' a k)
  choose J hJ using fun a k => eventually_atTop.1 (h a k)
  let Q := fun m a k j => if J a k ≤ j then P m a k j / (H a k * d a k ^ j) else 0
  have hp (a k j : ℕ) : 0 < H a k * d a k ^ j := mul_pos (hH a k) (pow_pos (hd a k) _)
  have hQ (m a k j : ℕ) : 0 ≤ Q m a k j := by
    unfold Q
    split
    · exact div_nonneg (hP _ _ _ _) (hp a k j).le
    · exact le_rfl
  have ht (a k j : ℕ) :
      ∀ᶠ N in atTop, ∑ m ∈ C N, w N m * Q m a k j ≤ budget q a k j := by
    by_cases ht : J a k ≤ j
    · filter_upwards [hJ a k j ht] with N hN
      simp only [Q, ite_eq_left ht, ← mul_div_assoc, ← Finset.sum_div]
      exact (div_le_iff₀ (hp a k j)).mpr (hN.trans (hc a k j))
    · refine Eventually.of_forall fun N => ?_
      simp only [Q, ite_eq_right ht, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg (baseWeight_pos a k).le
        (mul_nonneg (sub_nonneg.mpr (hq' a k).le) (pow_nonneg (hq a k) _))
  obtain ⟨φ, hφ, hφ'⟩ := select_score C w hC hw hw' Q hQ hq ht
  refine ⟨φ, hφ, fun a k => ⟨H a k, d a k, (hd a k).le, hd' a k, ?_⟩⟩
  filter_upwards [eventually_ge_atTop (J a k)] with j hj
  filter_upwards [hφ' a k j] with n hn
  simp only [Q, ite_eq_left hj, div_le_one (hp a k j)] at hn
  exact hn

theorem window_select (w : ℕ → ℕ → ℝ) (hw : ∀ N m, 0 ≤ w N m)
    (hw' : ∀ᶠ N in atTop, ∑ m ∈ Finset.Icc N (2 * N), w N m = 1)
    (P : ℕ → ℕ → ℕ → ℕ → ℝ) (hP : ∀ m a k j, 0 ≤ P m a k j)
    (havg : ∀ a k, ∃ K r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ j : ℕ in atTop,
      ∀ᶠ N in atTop, ∑ m ∈ Finset.Icc N (2 * N), w N m * P m a k j ≤ K * r ^ j) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ a k, ∃ K d : ℝ, 0 ≤ d ∧ d < 1 ∧
      ∀ᶠ j : ℕ in atTop, ∀ᶠ n in atTop, P (φ n) a k j ≤ K * d ^ j :=
  window_select_of (fun N => Finset.Icc N (2 * N)) w
    (Eventually.of_forall fun _ _ hm => (Finset.mem_Icc.mp hm).1) hw
    (hw'.mono fun _ h => h.ge) P hP havg

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
