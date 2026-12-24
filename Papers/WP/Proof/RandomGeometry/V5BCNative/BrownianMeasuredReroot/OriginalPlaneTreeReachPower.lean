import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeReachBarrier
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTrapProof

/-! The candidate count has polynomially decreasing critical expectation.
Only an eventual inverse-square lower bound on the blocking probability
is used. -/

noncomputable section
set_option autoImplicit false

open Filter

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {x b : ℤ} {p M : ℝ}

theorem demand_bound (hb : 0 ≤ b) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hm : 0 ≤ M) (h₀ : 2 ≤ M * spineFactor p b)
    (ha : ∀ y : ℤ, b < y → ∀ n,
      allowance n y true ≤ 6 - 12 * (2 * p / (y : ℝ) ^ 2))
    (n : ℕ) (hx : b ≤ x) :
    demand n x false ≤ M * spineFactor p x ∧
      (b < x → demand n x true ≤ (1 - 2 * p / (x : ℝ) ^ 2) * (M * spineFactor p x)) := by
  induction n generalizing x with
  | zero =>
    have hf := mul_nonneg hm (factor_pos (p := p) (hb.trans hx)).le
    simp only [demand, trees, Finset.sum_empty]
    refine ⟨hf, fun ht => mul_nonneg ?_ hf⟩
    have ht' : 0 ≤ allowance 0 x true := Finset.sum_nonneg fun _ _ => restricted_nonneg _ _
    linarith only [ht', ha x ht 0]
  | succ n ih =>
    rcases hx.eq_or_lt with rfl | ht
    · exact ⟨(demand_crude _ _ hb false).trans h₀, fun hh => (lt_irrefl _ hh).elim⟩
    have h := ih hx
    have hs := demand_child_sum hp hp' (hb.trans_lt ht) hm
      (ih (x := x - 1) (by omega)).1 (h.2 ht) (ih (x := x + 1) (by omega)).1
    refine ⟨?_, fun _ => demand_advance (hb.trans_lt ht) hs h.1 (ha x ht n)⟩
    simpa using demand_advance (locked := false) (d := 0) (hb.trans_lt ht) hs h.1
      (by simpa using allowance_le n x false)

theorem demand_power :
    ∃ M p : ℝ, 0 < M ∧ 0 < p ∧ p ≤ 1 ∧ ∀ x : ℤ, 0 ≤ x → ∀ n,
      demand n x false ≤ M * spineFactor p x := by
  obtain ⟨ε, hε, ht⟩ := trap_mass
  obtain ⟨a, ha⟩ := eventually_atTop.1 ht
  let b := max a 0
  let p := min (1 : ℝ) (ε / 24)
  have hb : 0 ≤ b := le_max_right _ _
  have hp : 0 < p := lt_min zero_lt_one (by positivity)
  have hp' : p ≤ 1 := min_le_left _ _
  have hf := factor_pos (p := p) hb
  let M := 2 / spineFactor p b
  have hm : 0 < M := by unfold M; positivity
  have h₀ : 2 ≤ M * spineFactor p b := (div_mul_cancel₀ _ hf.ne').ge
  refine ⟨M, p, hm, hp, hp', ?_⟩
  intro x hx n
  rcases le_or_gt x b with he | he
  · have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
    refine (demand_crude n x hx false).trans (h₀.trans ?_)
    apply mul_le_mul_of_nonneg_left _ hm.le
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.mpr hp.le)
  have hu (y : ℤ) (hy : b < y) (n : ℕ) :
      allowance n y true ≤ 6 - 12 * (2 * p / (y : ℝ) ^ 2) := by
    refine (allowance_trap n (ha y ((le_max_left a 0).trans hy.le))).trans ?_
    rw [← mul_div_assoc]
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (by linarith only [show p ≤ ε / 24 from min_le_right _ _]) (sq_nonneg _)) _
  exact (demand_bound hb hp.le hp' hm.le h₀ hu n he.le).1

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
