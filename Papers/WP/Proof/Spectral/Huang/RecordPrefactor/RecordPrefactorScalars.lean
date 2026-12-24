import Papers.WP.Proof.Spectral.Huang.LocalRecords.RecordPrefactorBound

noncomputable section
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup Finset Real

/-- Exact cusp degree A_out of the single label factor, before the later
coarsening A_out<=delta+1. Unavailable allocations already vanish. -/
lemma record_label_degree_outside {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (r : RetainedRecord p h a R) (n : ℕ) :
    (n.descFactorial (r.val.outside a) : ℝ) /
      ((a.factorial : ℝ) * ∏ B : p.Block, ((r.val.cusps B).factorial : ℝ)) ≤
        (n+1 : ℝ)^(r.val.outside a) := by
  have ha : (1 : ℝ) ≤ a.factorial := by exact_mod_cast Nat.factorial_pos a
  have hp : (1 : ℝ) ≤ ∏ B : p.Block, ((r.val.cusps B).factorial : ℝ) := by
    apply one_le_prod₀
    intro B _hB
    exact_mod_cast Nat.factorial_pos (r.val.cusps B)
  have hd : (1 : ℝ) ≤ (a.factorial : ℝ) * ∏ B : p.Block, ((r.val.cusps B).factorial : ℝ) := by nlinarith
  have hdp : (0 : ℝ) < (a.factorial : ℝ) * ∏ B : p.Block, ((r.val.cusps B).factorial : ℝ) := by linarith
  calc
    _ ≤ (n.descFactorial (r.val.outside a) : ℝ) :=
      (div_le_iff₀ hdp).mpr (le_mul_of_one_le_right (Nat.cast_nonneg _) hd)
    _ ≤ (n : ℝ)^(r.val.outside a) := by exact_mod_cast Nat.descFactorial_le_pow n (r.val.outside a)
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _

lemma factorial_record_cost (B : ℝ) (C d : ℕ) (hB : 0 ≤ B) (hBC : B ≤ C) (hC : 2 ≤ C) :
    B^d * (d.factorial : ℝ) ≤ ((C*(d+1) : ℕ) : ℝ)^(C*(d+1)) := by
  have hfac : (d.factorial : ℝ) ≤ ((d+1 : ℕ) : ℝ)^d := by
    have h₀ : (d.factorial : ℝ) ≤ (d : ℝ)^d := by exact_mod_cast Nat.factorial_le_pow d
    exact h₀.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by norm_cast; omega) d)
  have hA : (1 : ℝ) ≤ ((C*(d+1) : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ C*(d+1) by nlinarith)
  calc
    _ ≤ (C : ℝ)^d * ((d+1 : ℕ) : ℝ)^d :=
      mul_le_mul (pow_le_pow_left₀ hB hBC d) hfac (Nat.cast_nonneg _) (by positivity)
    _ = ((C*(d+1) : ℕ) : ℝ)^d := by rw [← mul_pow, Nat.cast_mul]
    _ ≤ _ := pow_le_pow_right₀ hA (by nlinarith)

end WP.V5.Spectral.RetainedProof
