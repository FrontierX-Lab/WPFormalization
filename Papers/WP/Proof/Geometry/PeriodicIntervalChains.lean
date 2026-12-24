import Papers.WP.Proof.Geometry.ActualIdealCycleParabolic
import Mathlib.Analysis.Real.Cardinality

noncomputable section
open Set

namespace WP.Geometry.PeriodicIntervalChains

/-- The actual finite consecutive intervals cover the interval between the chain ends.
No monotonicity, coverage or ordering table is an input. -/
theorem exists_chain_piece (r : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (x : ℝ)
    (hx : r m ≤ x ∧ x ≤ r 0) : ∃ k : ℕ, k < m ∧ r (k+1) ≤ x ∧ x ≤ r k := by
  induction m generalizing x with
  | zero => omega
  | succ m ih =>
    by_cases hle : x ≤ r m
    · exact ⟨m, Nat.lt_succ_self m, hx.1, hle⟩
    · have hm' : 0 < m := by
        by_contra hh
        have he : m=0 := by omega
        subst m
        exact hle hx.2
      obtain ⟨k, hk, hlow, hupp⟩ := ih hm' x ⟨(lt_of_not_ge hle).le, hx.2⟩
      exact ⟨k, Nat.lt_trans hk (Nat.lt_succ_self m), hlow, hupp⟩

/-- A genuine positive displacement of a finite chain makes its integer translates
cover the real line, including the single-interval case and both integer directions. -/
theorem exists_periodic_closed_piece (r : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (s : ℝ)
    (hs : 0 < s) (hperiod : r m = r 0 - s) (x : ℝ) :
    ∃ k : ℕ, k < m ∧ ∃ t : ℤ, r (k+1)+(t : ℝ)*s ≤ x ∧ x ≤ r k+(t : ℝ)*s := by
  obtain ⟨n, hlo, hhi⟩ := WP.Geometry.HyperbolicDirichlet.exists_signed_period_reduce
    s hs.ne' (r m) x
  rw [abs_of_pos hs] at hhi
  have hupper : x+(n : ℝ)*s ≤ r 0 := by linarith
  obtain ⟨k, hk, hlow, hupp⟩ := exists_chain_piece r m hm (x+(n : ℝ)*s) ⟨hlo, hupper⟩
  refine ⟨k, hk, -n, ?_, ?_⟩ <;> push_cast <;> linarith

/-- Exactly the real endpoints of all integer-period translates of the actual finite
chain. This is a countable set, not a presumed exceptional-set or tiling interface. -/
def periodicEndpoints (r : ℕ → ℝ) (m : ℕ) (s : ℝ) : Set ℝ :=
  range (fun p : Fin (m+1) × ℤ => r p.1+(p.2 : ℝ)*s)

theorem periodicEndpoints_countable (r : ℕ → ℝ) (m : ℕ) (s : ℝ) :
    (periodicEndpoints r m s).Countable := countable_range _

theorem mem_periodicEndpoints (r : ℕ → ℝ) (m : ℕ) (s : ℝ)
    (k : ℕ) (hk : k ≤ m) (t : ℤ) : r k+(t : ℝ)*s ∈ periodicEndpoints r m s :=
  ⟨(⟨k, Nat.lt_succ_of_le hk⟩, t), rfl⟩

theorem exists_periodic_open_piece (r : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (s : ℝ)
    (hs : 0 < s) (hperiod : r m = r 0 - s) (x : ℝ)
    (hx : x ∉ periodicEndpoints r m s) :
    ∃ k : ℕ, k < m ∧ ∃ t : ℤ, x ∈ Ioo (r (k+1)+(t : ℝ)*s) (r k+(t : ℝ)*s) := by
  obtain ⟨k, hk, t, hlow, hupp⟩ := exists_periodic_closed_piece r m hm s hs hperiod x
  have hlow' : r (k+1)+(t : ℝ)*s < x := lt_of_le_of_ne hlow (by
    intro he
    apply hx
    rw [← he]
    exact mem_periodicEndpoints r m s (k+1) hk t)
  have hupp' : x < r k+(t : ℝ)*s := lt_of_le_of_ne hupp (by
    intro he
    apply hx
    rw [he]
    exact mem_periodicEndpoints r m s k hk.le t)
  exact ⟨k, hk, t, hlow', hupp'⟩

/-- Every genuinely nonempty open interval meets an OPEN member of the proved periodic
cover. The choice avoids the actual countable endpoint set using real uncountability. -/
theorem exists_open_piece_meeting (r : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (s : ℝ)
    (hs : 0 < s) (hperiod : r m = r 0 - s) (l u : ℝ) (hlu : l < u) :
    ∃ x ∈ Ioo l u, ∃ k : ℕ, k < m ∧ ∃ t : ℤ,
      x ∈ Ioo (r (k+1)+(t : ℝ)*s) (r k+(t : ℝ)*s) := by
  have hnot : ¬ Ioo l u ⊆ periodicEndpoints r m s := by
    intro hsub
    have hc := (periodicEndpoints_countable r m s).mono hsub
    exact (not_le_of_gt hlu) (Cardinal.Real.Ioo_countable_iff.mp hc)
  obtain ⟨x, hx, hn⟩ := not_subset.mp hnot
  exact ⟨x, hx, exists_periodic_open_piece r m hm s hs hperiod x hn⟩

end WP.Geometry.PeriodicIntervalChains
