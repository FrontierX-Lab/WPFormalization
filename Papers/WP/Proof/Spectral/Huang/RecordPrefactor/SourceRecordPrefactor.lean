import Papers.WP.Proof.Spectral.Huang.RecordPrefactor.ActualRecordPrefactor

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External Finset Real

/-- Literal J_P times the actual small-volume/label prefactor A_e. -/
def recordFullPrefactor {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} {p : CarrierPattern k} {h a R : ℕ} (r : RetainedRecord p h a R)
    (n : ℕ) (x : Fin k → ℝ) : ℝ := p.jacobian x * recordPrefactor G r n x

lemma recordFullPrefactor_unavailable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} {p : CarrierPattern k} {h a R : ℕ} (r : RetainedRecord p h a R)
    (n : ℕ) (hn : n < r.val.outside a) (x : Fin k → ℝ) : recordFullPrefactor G r n x = 0 := by
  unfold recordFullPrefactor recordPrefactor
  rw [unavailable_label_zero r n hn]
  ring

/-- The available-allocation factorial formula printed in the source.
The giant recorded cusp entry is zero, so its factorial is the unit1. -/
theorem recordFullPrefactor_factorial {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} {p : CarrierPattern k} {h a R : ℕ} (r : RetainedRecord p h a R)
    (n : ℕ) (hn : r.val.outside a ≤ n) (x : Fin k → ℝ) :
    recordFullPrefactor G r n x = p.jacobian x *
      wpVolume G h (a+k) (carrierBoundaryLengths a x) *
      ((n.factorial : ℝ) / ((a.factorial : ℝ) * ((n-r.val.outside a).factorial : ℝ) *
        ∏ B : p.Block, ((r.val.cusps B).factorial : ℝ))) *
      ∏ B ∈ univ.erase r.val.star, smallVolume G r B x := by
  have hf : ((n-r.val.outside a).factorial : ℝ) * (n.descFactorial (r.val.outside a) : ℝ) = n.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hn
  have hnp : ((n-r.val.outside a).factorial : ℝ) ≠ 0 := by positivity
  have hap : (a.factorial : ℝ) ≠ 0 := by positivity
  have hprod : (∏ B : p.Block, ((r.val.cusps B).factorial : ℝ)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro B _hB
    positivity
  unfold recordFullPrefactor recordPrefactor
  rw [← hf]
  field_simp

lemma record_cusp_factorials_erase_star {k : ℕ} {p : CarrierPattern k} {h a R : ℕ}
    (r : RetainedRecord p h a R) :
    (∏ B : p.Block, ((r.val.cusps B).factorial : ℝ)) =
      ∏ B ∈ univ.erase r.val.star, ((r.val.cusps B).factorial : ℝ) := by
  rw [← prod_erase_mul univ (fun B : p.Block => ((r.val.cusps B).factorial : ℝ)) (mem_univ r.val.star)]
  simp only [r.property.2.1, Nat.factorial_zero, Nat.cast_one, mul_one]

theorem recordFullPrefactor_source_factorial {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} {p : CarrierPattern k} {h a R : ℕ} (r : RetainedRecord p h a R)
    (n : ℕ) (hn : r.val.outside a ≤ n) (x : Fin k → ℝ) :
    recordFullPrefactor G r n x = p.jacobian x *
      wpVolume G h (a+k) (carrierBoundaryLengths a x) *
      ((n.factorial : ℝ) / ((a.factorial : ℝ) * ((n-r.val.outside a).factorial : ℝ) *
        ∏ B ∈ univ.erase r.val.star, ((r.val.cusps B).factorial : ℝ))) *
      ∏ B ∈ univ.erase r.val.star, smallVolume G r B x := by
  rw [recordFullPrefactor_factorial G r n hn x, record_cusp_factorials_erase_star r]

/-- Exact source(b) prefactor estimate. The cusp exponent is A_out itself,
and C is fixed before every record/n/boundary vector. No ambient genus or
large-genus hypothesis occurs, and unavailable labels are zero beforehand. -/
theorem source_record_prefactor_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {k : ℕ} (p : CarrierPattern k) (h a R n : ℕ)
      (r : RetainedRecord p h a R), 3 ≤ 2*h+a+k →
      ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
      |recordFullPrefactor G r n x| ≤ (n+1 : ℝ)^(r.val.outside a) *
        ((C*(r.val.deficit h a+1) : ℕ) : ℝ)^(C*(r.val.deficit h a+1)) *
          (1+∑ i, x i)^k * exp ((∑ i, x i)-(∑ i ∈ r.val.star.val, x i)/2) := by
  obtain ⟨U, hU, hpref⟩ := actual_record_prefactor_outside_degree P G
  let B := U*(4*Real.pi^2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨C, hC⟩ := exists_nat_gt (max B 2)
  have hBC : B ≤ (C : ℝ) := (le_max_left _ _).trans hC.le
  have hC2 : 2 ≤ C := by
    have h2R : (2 : ℝ) ≤ C := (le_max_right _ _).trans hC.le
    exact_mod_cast h2R
  refine ⟨C, hC2, ?_⟩
  intro k p h a R n r hst x hx
  let δ := r.val.deficit h a
  let Λ := ∑ i, x i
  have hΛ : 0 ≤ Λ := sum_nonneg (fun i _hi => hx i)
  have hp := hpref p h a R n r hst x hx
  have hj := p.jacobian_upper x hx
  have hj0 := p.jacobian_nonneg x hx
  have hp0 : 0 ≤ recordPrefactor G r n x := by
    unfold recordPrefactor smallVolume wpVolume
    positivity
  have hcost := factorial_record_cost B C δ hB hBC hC2
  unfold recordFullPrefactor
  rw [abs_mul, abs_of_nonneg hj0, abs_of_nonneg hp0]
  calc
    _ ≤ (1+Λ)^k * ((n+1 : ℝ)^(r.val.outside a) *
        (B^δ*(δ.factorial : ℝ)) * exp (Λ-(∑ i ∈ r.val.star.val, x i)/2)) := by
      exact mul_le_mul hj hp hp0 (by positivity)
    _ ≤ (1+Λ)^k * ((n+1 : ℝ)^(r.val.outside a) *
        ((C*(δ+1) : ℕ) : ℝ)^(C*(δ+1)) * exp (Λ-(∑ i ∈ r.val.star.val, x i)/2)) := by
      gcongr
    _ = _ := by dsimp [Λ, δ]; ring

end WP.V5.Spectral.RetainedProof
