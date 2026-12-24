import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangBoundaryObjects
import Papers.WP.Proof.Spectral.Huang.RawUpper.RawLogCosts

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.LiteralSkeletonProof
open WP WP.External Finset Real

/-- The source boundary/Jacobian multiplier for the same actual volumes,
actual unordered pattern and actual slot lengths. It is valid even off the
paired-length diagonal, hence applies in particular to actual edge lengths. -/
theorem actual_boundary_weight_multiplier {P : PsiTheory} (G : WeilPeterssonGeometry P)
    {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (q : ComplementaryAllocation p g n h₀ a₀) (hst : 3 ≤ 2*h₀+a₀+k)
    (x : Fin k → ℝ) (hx : ∀i,0≤x i) :
    p.jacobian x*labeledBoundaryWeight G q x ≤
      ((1+∑i,x i)^k*exp (∑i,x i))*q.labeledWeight G := by
  have hb : 1 ≤ p.blocks.card := p.blocks_nonempty.card_pos
  have hk : 1 ≤ k := hb.trans (RawUpper.pattern_blocks_card_le p)
  calc
    _ ≤ p.jacobian x*(q.labeledWeight G*exp (∑i,x i)) :=
      mul_le_mul_of_nonneg_left (labeledBoundaryWeight_upper G q x hk hst hx)
        (p.jacobian_nonneg x hx)
    _ ≤ (1+∑i,x i)^k*(q.labeledWeight G*exp (∑i,x i)) :=
      mul_le_mul_of_nonneg_right (p.jacobian_upper x hx)
        (mul_nonneg (q.labeledWeight_nonneg G) (exp_pos _).le)
    _ = _ := by ring

/-- Every actual finite sub-sum acquires exactly the source multiplier.
This is an ordinary positive finite-sum theorem; the sharp zero-length
bounds are produced independently in the joint theorem, not assumed there. -/
theorem actual_boundary_finite_sum_multiplier {P : PsiTheory} (G : WeilPeterssonGeometry P)
    {k : ℕ} {p : CarrierPattern k} {g n h₀ a₀ : ℕ}
    (hst : 3 ≤ 2*h₀+a₀+k) (x : Fin k → ℝ) (hx : ∀i,0≤x i)
    (S : Finset (ComplementaryAllocation p g n h₀ a₀)) :
    (∑q∈S,p.jacobian x*labeledBoundaryWeight G q x) ≤
      ((1+∑i,x i)^k*exp (∑i,x i))*(∑q∈S,q.labeledWeight G) := by
  rw [mul_sum]
  exact sum_le_sum (fun q _ => actual_boundary_weight_multiplier G q hst x hx)

/-- Version for the literal near-tail filter, with no boundary model map. -/
theorem actual_boundary_near_multiplier {P : PsiTheory} (G : WeilPeterssonGeometry P)
    {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ R J : ℕ)
    (hst : 3 ≤ 2*h₀+a₀+k) (x : Fin k → ℝ) (hx : ∀i,0≤x i) :
    (∑q : ComplementaryAllocation p g n h₀ a₀,
      if R+1≤q.deficit ∧ q.deficit≤J then p.jacobian x*labeledBoundaryWeight G q x else 0) ≤
      ((1+∑i,x i)^k*exp (∑i,x i))*patternNearTail G p g n h₀ a₀ R J := by
  simpa only [sum_filter,patternNearTail] using actual_boundary_finite_sum_multiplier G hst x hx
    ((univ : Finset (ComplementaryAllocation p g n h₀ a₀)).filter
      (fun q => R+1≤q.deficit ∧ q.deficit≤J))

/-- Version for the literal deep-tail filter. -/
theorem actual_boundary_deep_multiplier {P : PsiTheory} (G : WeilPeterssonGeometry P)
    {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ R J : ℕ)
    (hst : 3 ≤ 2*h₀+a₀+k) (x : Fin k → ℝ) (hx : ∀i,0≤x i) :
    (∑q : ComplementaryAllocation p g n h₀ a₀,
      if R+1≤q.deficit ∧ J<q.deficit then p.jacobian x*labeledBoundaryWeight G q x else 0) ≤
      ((1+∑i,x i)^k*exp (∑i,x i))*patternDeepTail G p g n h₀ a₀ R J := by
  simpa only [sum_filter,patternDeepTail] using actual_boundary_finite_sum_multiplier G hst x hx
    ((univ : Finset (ComplementaryAllocation p g n h₀ a₀)).filter
      (fun q => R+1≤q.deficit ∧ J<q.deficit))

end WP.V5.Spectral.LiteralSkeletonProof
