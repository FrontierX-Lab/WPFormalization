import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

noncomputable section
set_option autoImplicit false
open Filter Set
open scoped Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

/-- Extend a germ to both directions. Each step preserves the entire previous
closed interval, since its new pieces agree near the two joining times. -/
theorem global_of_uniform_germ_extension {P : Type*} (Sol : (ℝ → P) → ℝ → Prop)
    (hCongr : ∀ {γ η t}, η =ᶠ[𝓝 t] γ → Sol γ t → Sol η t)
    {τ : ℝ} (hτ : 0 < τ)
    (hExtend : ∀ γ t, Sol γ t → ∃ η, η =ᶠ[𝓝 t] γ ∧
      ∀ s ∈ Ioo (t - τ) (t + τ), Sol η s)
    (γ₀ : ℝ → P) (h₀ : Sol γ₀ 0) :
    ∃ Γ, Γ =ᶠ[𝓝 0] γ₀ ∧ ∀ t, Sol Γ t := by
  classical
  let δ := τ / 2
  have hδ : 0 < δ := half_pos hτ
  let r (n : ℕ) := ((n : ℝ) + 1) * δ
  let J (n : ℕ) := Icc (-(r n)) (r n)
  have hr (n : ℕ) : 0 < r n :=
    mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one) hδ
  have hr0 : r 0 = δ := by simp [r]
  have hrSucc (n : ℕ) : r (n + 1) = r n + δ := by
    simp only [r, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  have hMono : Monotone J := by
    intro m n hmn
    have hOrder : r m ≤ r n :=
      mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hmn) 1) hδ.le
    exact Icc_subset_Icc (neg_le_neg hOrder) hOrder
  obtain ⟨γ₁, hγ₁, hInitial⟩ := hExtend γ₀ 0 h₀
  have hFirst : ∀ t ∈ J 0, Sol γ₁ t := by
    intro t ht
    change -(r 0) ≤ t ∧ t ≤ r 0 at ht
    rw [hr0] at ht
    exact hInitial t ⟨by dsimp [δ] at ht; linarith [ht.1],
      by dsimp [δ] at ht; linarith [ht.2]⟩
  have hStep (n : ℕ) (γ : ℝ → P) (hγ : ∀ t ∈ J n, Sol γ t) :
      ∃ η, EqOn η γ (J n) ∧ ∀ t ∈ J (n + 1), Sol η t := by
    let a := -(r n)
    let b := r n
    have hab : a ≤ b := by dsimp [a, b]; linarith [hr n]
    obtain ⟨left, hLeft, hLeftSol⟩ := hExtend γ a (hγ a ⟨le_rfl, hab⟩)
    obtain ⟨right, hRight, hRightSol⟩ := hExtend γ b (hγ b ⟨hab, le_rfl⟩)
    let η (t : ℝ) := if t < a then left t else if b < t then right t else γ t
    refine ⟨η, ?_, ?_⟩
    · intro t ht
      change (if t < a then left t else if b < t then right t else γ t) = γ t
      rw [ite_eq_right (not_lt_of_ge ht.1), ite_eq_right (not_lt_of_ge ht.2)]
    intro t ht
    change -(r (n + 1)) ≤ t ∧ t ≤ r (n + 1) at ht
    rw [hrSucc] at ht
    by_cases ha : t < a
    · have hDomain : t ∈ Ioo (a - τ) (a + τ) := by
        dsimp [a, δ] at ht ha ⊢
        exact ⟨by linarith [ht.1], by linarith⟩
      apply hCongr ?_ (hLeftSol t hDomain)
      filter_upwards [Iio_mem_nhds ha] with s hs
      exact ite_eq_left hs
    by_cases hb : b < t
    · have hDomain : t ∈ Ioo (b - τ) (b + τ) := by
        dsimp [b, δ] at ht hb ⊢
        exact ⟨by linarith, by linarith [ht.2]⟩
      apply hCongr ?_ (hRightSol t hDomain)
      filter_upwards [Ioi_mem_nhds hb] with s hs
      exact (ite_eq_right (not_lt_of_ge (hab.trans hs.le))).trans (ite_eq_left hs)
    have htJ : t ∈ J n := ⟨le_of_not_gt ha, le_of_not_gt hb⟩
    have hLeftEq : ∀ᶠ s in 𝓝 t, s < a → left s = γ s := by
      rcases eq_or_lt_of_le htJ.1 with h | h
      · subst t
        exact hLeft.mono fun _ hs _ => hs
      · filter_upwards [Ioi_mem_nhds h] with s hs hs'
        exact (lt_asymm (show a < s from hs) hs').elim
    have hRightEq : ∀ᶠ s in 𝓝 t, b < s → right s = γ s := by
      rcases eq_or_lt_of_le htJ.2 with h | h
      · subst t
        exact hRight.mono fun _ hs _ => hs
      · filter_upwards [Iio_mem_nhds h] with s hs hs'
        exact (lt_asymm (show s < b from hs) hs').elim
    apply hCongr ?_ (hγ t htJ)
    filter_upwards [hLeftEq, hRightEq] with s hs hs'
    by_cases ha' : s < a
    · exact (ite_eq_left ha').trans (hs ha')
    by_cases hb' : b < s
    · exact (ite_eq_right ha').trans ((ite_eq_left hb').trans (hs' hb'))
    exact (ite_eq_right ha').trans (ite_eq_right hb')
  choose extend heq hsol using hStep
  let C : ∀ n, {γ : ℝ → P // ∀ t ∈ J n, Sol γ t} := by
    intro n
    induction n with
    | zero => exact ⟨γ₁, hFirst⟩
    | succ n prev => exact ⟨extend n prev.val prev.property, hsol n prev.val prev.property⟩
  have hCoherent (n m : ℕ) (hnm : n ≤ m) : EqOn (C m).val (C n).val (J n) := by
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih =>
      exact fun t ht => (heq m (C m).val (C m).property (hMono hnm ht)).trans (ih ht)
  have hCover (t : ℝ) : ∃ n : ℕ, t ∈ Ioo (-(r n)) (r n) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (|t| / δ)
    have hR : (n : ℝ) * δ < r n := by dsimp [r]; linarith
    exact ⟨n, abs_lt.mp (lt_trans ((div_lt_iff₀ hδ).mp hn) hR)⟩
  choose index hIndex using hCover
  let Γ (t : ℝ) := (C (index t)).val t
  have hAgrees (n : ℕ) : EqOn Γ (C n).val (J n) := by
    intro t ht
    rcases le_total n (index t) with h | h
    · exact hCoherent n (index t) h ht
    · exact (hCoherent (index t) n h (Ioo_subset_Icc_self (hIndex t))).symm
  refine ⟨Γ, ?_, fun t => ?_⟩
  · have hGerm : Γ =ᶠ[𝓝 (0 : ℝ)] γ₁ := by
      filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr (hr 0)) (hr 0)] with s hs
      exact hAgrees 0 hs
    exact hGerm.trans hγ₁
  · have ht := hIndex t
    apply hCongr ?_ ((C (index t)).property t (Ioo_subset_Icc_self ht))
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact hAgrees (index t) (Ioo_subset_Icc_self hs)

end WP.V5.Geometry.ConformalNormal.MetricConstruction
