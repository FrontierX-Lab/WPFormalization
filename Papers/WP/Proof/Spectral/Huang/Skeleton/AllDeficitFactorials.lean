import Papers.WP.Proof.Spectral.Huang.Raw.CarrierPointwise

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.AllGenusWeightProof
open WP WP.External Finset RawFollowup

/-- Removing the actual largest component leaves factorial mass at most the
actual deficit. This proves the source binomial bound for every deficit,
including deficits beyond N/2. -/
theorem allocation_factorial_all_deficits {k : ℕ} {p : CarrierPattern k}
    {g n h₀ a₀ : ℕ} (q : ComplementaryAllocation p g n h₀ a₀)
    (hg : 2 ≤ g) (hst : 3 ≤ 2*h₀+a₀+k) :
    (∏ B : p.Block, ((q.factorialIndex B).factorial : ℝ)) /
      ((ambientFactorialIndex g n).factorial : ℝ) ≤
        1 / (Nat.choose (ambientFactorialIndex g n) q.deficit : ℝ) := by
  classical
  let star := largestBlock q
  let S : Finset p.Block := univ.erase star
  have hi := largest_deficit_identity q hg hst
  have hs := sum_erase_add (univ : Finset p.Block) q.factorialIndex (mem_univ star)
  have ht := allocation_factorial_sum_le_N q hg hst
  have hoff : ∑ B ∈ S, q.factorialIndex B ≤ q.deficit := by
    dsimp [S,star] at *
    omega
  have hprod : (∏ B ∈ S, ((q.factorialIndex B).factorial : ℝ)) ≤
      ((∑ B ∈ S, q.factorialIndex B).factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.prod_factorial_dvd_factorial_sum S q.factorialIndex)
  have hprod' : (∏ B ∈ S, ((q.factorialIndex B).factorial : ℝ)) ≤
      (q.deficit.factorial : ℝ) :=
    hprod.trans (by exact_mod_cast Nat.factorial_le hoff)
  have hmax : q.factorialIndex star = ambientFactorialIndex g n-q.deficit := by
    dsimp [star]
    omega
  have hfull : (∏ B : p.Block, ((q.factorialIndex B).factorial : ℝ)) =
      ((ambientFactorialIndex g n-q.deficit).factorial : ℝ) *
        ∏ B ∈ S, ((q.factorialIndex B).factorial : ℝ) := by
    rw [← prod_erase_mul (univ : Finset p.Block)
      (fun B => ((q.factorialIndex B).factorial : ℝ)) (mem_univ star),hmax]
    ring
  calc
    _ = (((ambientFactorialIndex g n-q.deficit).factorial : ℝ) *
        ∏ B ∈ S, ((q.factorialIndex B).factorial : ℝ)) /
          ((ambientFactorialIndex g n).factorial : ℝ) := by rw [hfull]
    _ ≤ (((ambientFactorialIndex g n-q.deficit).factorial : ℝ) *
        (q.deficit.factorial : ℝ)) / ((ambientFactorialIndex g n).factorial : ℝ) := by
      gcongr
    _ = _ := by
      rw [mul_comm (((ambientFactorialIndex g n-q.deficit).factorial:ℝ)),
        WP.Critical.cut_factorial_split_ratio _ _ (by omega),one_div]

end WP.V5.Spectral.AllGenusWeightProof
