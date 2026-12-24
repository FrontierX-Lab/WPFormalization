import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-!
# Reciprocal summability from a square-root counting bound

A counting estimate for arbitrary finite subsets implies local finiteness.
Grouping roots in the annuli `[4^k,4^(k+1))` then gives a geometric majorant
for the sum of reciprocal norms. The enumeration need not be ordered.
-/

noncomputable section
namespace WP.Analysis
open Real Set

/-- A uniform finite-subset counting bound makes every bounded ball finite. -/
theorem finite_roots_in_ball_of_sqrt_count (roots : ℕ → ℂ) (C : ℝ)
    (hcount : ∀ s : Finset ℕ, ∀ R : ℝ, 1 ≤ R →
      (∀ n ∈ s, ‖roots n‖ ≤ R) → (s.card : ℝ) ≤ C * Real.sqrt R)
    (R : ℝ) (hR : 1 ≤ R) : {n : ℕ | ‖roots n‖ ≤ R}.Finite := by
  by_contra hinf
  obtain ⟨N, hN⟩ := exists_nat_gt (C * Real.sqrt R)
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have h := hcount s R hR (fun n hn => hs hn)
  rw [hcard] at h
  exact (not_le_of_gt hN) h

/-- A square-root counting bound implies summability of reciprocal root norms.
The nonzero-root hypothesis needed for a canonical product is not needed for
this estimate itself: the real inverse is totalized at zero, and every bounded
ball is already finite by the counting hypothesis. -/
theorem summable_inv_norm_of_sqrt_count (roots : ℕ → ℂ) (C : ℝ) (hC : 0 < C)
    (hcount : ∀ s : Finset ℕ, ∀ R : ℝ, 1 ≤ R →
      (∀ n ∈ s, ‖roots n‖ ≤ R) → (s.card : ℝ) ≤ C * Real.sqrt R) :
    Summable (fun n : ℕ => ‖roots n‖⁻¹) := by
  classical
  let level (n : ℕ) : ℕ :=
    if h : 1 ≤ ‖roots n‖ then
      (Classical.choose (exists_nat_pow_near h (by norm_num : (1 : ℝ) < 4))) + 1
    else 0
  let s (k : ℕ) : Set ℕ := {n | level n = k}
  have hpartition : ∀ n : ℕ, ∃! k : ℕ, n ∈ s k := by
    intro n
    exact ⟨level n, rfl, fun k hk => hk.symm⟩
  have hlevel (n k : ℕ) (hn : n ∈ s (k + 1)) :
      (4 : ℝ) ^ k ≤ ‖roots n‖ ∧ ‖roots n‖ < 4 ^ (k + 1) := by
    change level n = k + 1 at hn
    dsimp [level] at hn
    split_ifs at hn with h
    · have heq := Nat.add_right_cancel hn
      simpa only [heq] using Classical.choose_spec
        (exists_nat_pow_near h (by norm_num : (1 : ℝ) < 4))
  have hsmall : (s 0).Finite := by
    apply (finite_roots_in_ball_of_sqrt_count roots C hcount 1 le_rfl).subset
    intro n hn
    change ‖roots n‖ ≤ 1
    change level n = 0 at hn
    by_contra h
    have hnorm : 1 ≤ ‖roots n‖ := le_of_lt (not_le.mp h)
    simp [level, hnorm] at hn
  have hsum (k : ℕ) (u : Finset (s (k + 1))) :
      ∑ n ∈ u, ‖roots n‖⁻¹ ≤ 2 * C * (1 / 2 : ℝ) ^ k := by
    let emb : s (k + 1) ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
    have hcard : (u.card : ℝ) ≤ C * Real.sqrt ((4 : ℝ) ^ (k + 1)) := by
      have hc := hcount (u.map emb) ((4 : ℝ) ^ (k + 1))
        (one_le_pow₀ (by norm_num)) (by
          intro n hn
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hn
          exact (hlevel a k a.property).2.le)
      simpa only [Finset.card_map] using hc
    have hfour : (4 : ℝ) ^ (k + 1) = ((2 : ℝ) ^ (k + 1)) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm (k + 1) 2, pow_mul]
      norm_num
    rw [hfour, Real.sqrt_sq (by positivity)] at hcard
    calc
      _ ≤ ∑ _n ∈ u, ((4 : ℝ) ^ k)⁻¹ := by
        apply Finset.sum_le_sum
        intro n _
        exact inv_anti₀ (by positivity) (hlevel n k n.property).1
      _ = (u.card : ℝ) / (4 : ℝ) ^ k := by simp [div_eq_mul_inv]
      _ ≤ (C * (2 : ℝ) ^ (k + 1)) / (4 : ℝ) ^ k :=
        div_le_div_of_nonneg_right hcard (by positivity)
      _ = 2 * C * (1 / 2 : ℝ) ^ k := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_succ, div_pow]
        field_simp
        ring
  have hnonneg : 0 ≤ (fun n : ℕ => ‖roots n‖⁻¹) := fun n => by positivity
  apply (summable_partition hnonneg hpartition).2
  constructor
  · intro k
    cases k with
    | zero =>
        let := hsmall.fintype
        exact summable_of_hasFiniteSupport (Set.toFinite _)
    | succ k =>
        exact summable_of_sum_le (fun n => by positivity) (hsum k)
  · apply (summable_nat_add_iff 1).mp
    have hgeom := (summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).mul_left (2 * C)
    apply Summable.of_nonneg_of_le (fun k => tsum_nonneg (fun n => by positivity)) _ hgeom
    intro k
    exact Real.tsum_le_of_sum_le (fun n => by positivity) (hsum k)

end WP.Analysis
