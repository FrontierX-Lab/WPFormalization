import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeStarLevels

/-! The scale window of the third arm can be restricted to distances
exceeding (3/2)^j mesh lengths. All shorter cases have an unconditional
summable contribution to the normalized rate. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison

def distantStar (A : ℝ) (k j i : ℕ) : Set Observation :=
  localStar A k j i \ nearLevel (2 ^ j) i ((3 / 2) ^ j)

def distantRate (μ : ProbabilityMeasure Boltzmann.Triple) : Prop :=
  ∀ A : ℕ, 1 ≤ A → ∀ k : ℕ, 1 ≤ k → ∃ K c : ℝ, 0 ≤ c ∧ c < 1 ∧
    ∀ᶠ j : ℕ in atTop, (∑ i ∈ Finset.range (2 ^ j), (observedLaw μ).real
      (distantStar A k j i)) ≤ K * (2 * c) ^ j

theorem starRate_of_distantRate {μ : ProbabilityMeasure Boltzmann.Triple}
    (h : distantRate μ) : starRate μ := by
  intro A hA k hk
  obtain ⟨K, c, hc, hc', h₀⟩ := h A hA k hk
  let d := max c (3 / 4)
  have hd : 3 / 4 ≤ d := le_max_right _ _
  have hd₀ : 0 ≤ d := hc.trans (le_max_left _ _)
  refine ⟨max K 0 + 3, d, hd₀, max_lt hc' (by norm_num), ?_⟩
  filter_upwards [h₀] with j hj
  let ν := observedLaw μ
  let n : ℕ := 2 ^ j
  let L : ℝ := (3 / 2) ^ j
  have he (i : ℕ) : ν.real (localStar A k j i) ≤
      ν.real (distantStar A k j i) + ν.real (nearLevel n i L) := by
    have hs : localStar A k j i ⊆ distantStar A k j i ∪ nearLevel n i L := by
      intro w hw
      by_cases hm : w ∈ nearLevel n i L
      · exact Or.inr hm
      exact Or.inl ⟨hw, hm⟩
    exact (measureReal_mono hs).trans (measureReal_union_le _ _)
  refine (Finset.sum_le_sum (fun i _ => he i)).trans ?_
  rw [Finset.sum_add_distrib, add_mul]
  apply add_le_add
  · exact hj.trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        (le_max_left _ _) (by norm_num)) _) (by positivity) (le_max_right _ _))
  · have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
    have hL' : L ≤ (2 * d) ^ j := pow_le_pow_left₀ (by norm_num) (by linarith only [hd]) _
    exact (nearLevel_mass ν n (zero_le_one.trans hL)).trans (by linarith only [hL, hL'])

variable {q : Observation} {n i : ℕ} {a L : ℝ} {y : ℕ → I}

private theorem mesh_bound (hq : MetricBounds q.1) (hy : ∀ j ≤ n, q.1.2 (y j, y (j + 1)) ≤ a)
    (r t : ℕ) (hr : r ≤ t) (ht : t ≤ n + 1) :
    q.1.2 (y r, y t) ≤ (t : ℝ) * a - r * a := by
  induction t, hr using Nat.le_induction with
  | base => rw [hq.2.1, sub_self]
  | succ t _ ih =>
    have hs := ih (by omega)
    have hj := hq.2.2.2.1 (y r) (y t) (y (t + 1))
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hs, hj, hy t (by omega)]

theorem mesh_radius (hq : MetricBounds q.1)
    (hl : ∀ s t : I, q.1.1.2 s - q.1.1.2 t ≤ q.1.2 (s, t))
    (h₀ : y 0 = 0) (h₁ : q.1.1.2 (y (n + 1)) = -pathNegativeMinimum q.1.1.2)
    (hd : ((n : ℝ) + 1) * a = depth q.1.1.2)
    (hy : ∀ j ≤ n, q.1.2 (y j, y (j + 1)) ≤ a) (hi : i ≤ n + 1) :
    q.1.2 (0, y i) = (i : ℝ) * a := by
  have hu := mesh_bound hq hy 0 i (Nat.zero_le _) hi
  rw [h₀, Nat.cast_zero, zero_mul, sub_zero] at hu
  have hv := mesh_bound hq hy i (n + 1) hi le_rfl
  rw [Nat.cast_add, Nat.cast_one, hd] at hv
  have hg := hl 0 (y (n + 1))
  rw [h₁] at hg
  unfold depth at hv
  exact le_antisymm hu (by linarith only [hv, hg, hq.2.2.2.1 0 (y i) (y (n + 1))])

theorem far_arm (hq : MetricBounds q.1) (ha : 0 < a)
    (hd : ((n : ℝ) + 1) * a = depth q.1.1.2)
    (hfar : q ∉ nearLevel n i L) (s : I) (hs : q.1.2 (0, s) = ((i : ℝ) + 1) * a) :
    L * a < q.1.2 (s, q.2) := by
  have he : offset q n * a = q.1.2 (0, q.2) := by
    rw [offset, ← hd]
    field_simp
  have hl : L < |offset q n - ((i : ℝ) + 1)| := lt_of_not_ge hfar
  apply (mul_lt_mul_of_pos_right hl ha).trans_le
  rw [← abs_of_pos ha, ← abs_mul, sub_mul, he, ← hs, abs_le]
  have hg := hq.2.2.2.1 0 q.2 s
  rw [hq.2.2.1 q.2 s] at hg
  exact ⟨by linarith only [hg], by linarith only [hq.2.2.2.1 0 s q.2]⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
