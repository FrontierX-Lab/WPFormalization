import Papers.WP.Proof.Spectral.Huang.Skeleton.ExactNearScalarSeries
import Papers.WP.Proof.Spectral.Huang.Skeleton.SourceLabeledWeights
import Papers.WP.Proof.Spectral.Huang.Raw.AllocationCount

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.LiteralSkeletonProof
open WP WP.External Finset RawFollowup

/-- Finite fibre decomposition of the actual near sum. The sole numerical
fibre bound is discharged by the actual all-genus producer in the final theorem. -/
theorem literal_near_from_fibres {P : PsiTheory} (G : WeilPeterssonGeometry P)
    {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ R J : ℕ)
    (hg : 3 ≤ g) (hst : 3 ≤ 2*h₀+a₀+k)
    (hd : RawTailDomain g n (carrierComplexity h₀ a₀ k) R J)
    (P_b : ℝ) (hPb : 0 ≤ P_b)
    (hfibre : ∀ d : ℕ,
      (∑ q ∈ (univ : Finset (ComplementaryAllocation p g n h₀ a₀)).filter
        (fun q => q.deficit=d),q.labeledWeight G) ≤
        P_b*(p.blocks.card:ℝ)*(n+1:ℝ)^(d+1)*(d+3:ℝ)^(2*p.blocks.card)/
          (Nat.choose (ambientFactorialIndex g n) d:ℝ)) :
    let D := max (carrierComplexity h₀ a₀ k) (R+1)
    patternNearTail G p g n h₀ a₀ R J ≤
      2*P_b*(p.blocks.card:ℝ)*(D+3:ℝ)^(2*p.blocks.card)*
        (D.factorial:ℝ)/(g:ℝ)^D*(n+1:ℝ)^(D+1) := by
  classical
  let m := carrierComplexity h₀ a₀ k
  let D := max m (R+1)
  let x : ℕ → ℝ := fun d => (n+1:ℝ)^(d+1)*(d+3:ℝ)^(2*p.blocks.card)/
    (Nat.choose (ambientFactorialIndex g n) d:ℝ)
  have hrewrite : patternNearTail G p g n h₀ a₀ R J =
      ∑ d ∈ Icc D J, ∑ q ∈ (univ : Finset (ComplementaryAllocation p g n h₀ a₀)).filter
        (fun q => q.deficit=d),q.labeledWeight G := by
    rw [sum_fiberwise_eq_sum_filter]
    unfold patternNearTail
    rw [sum_filter]
    apply sum_congr rfl
    intro q _
    have hmin := deficit_ge_carrier q (by omega) hst
    have he : (R+1 ≤ q.deficit ∧ q.deficit≤J) ↔ q.deficit∈Icc D J := by
      simp only [mem_Icc,D,m,max_le_iff]
      omega
    simp only [he]
  have hm : 1 ≤ m := by dsimp [m,carrierComplexity];omega
  have hb : p.blocks.card ≤ m+2 := (RawUpper.pattern_blocks_card_le p).trans (by
    dsimp [m,carrierComplexity];omega)
  have hscalar := exact_near_scalar_series g n m R J p.blocks.card hg hm hb hd
  rw [hrewrite]
  calc
    _ ≤ ∑ d ∈ Icc D J, P_b*(p.blocks.card:ℝ)*x d := by
      apply sum_le_sum
      intro d _
      convert hfibre d using 1
      dsimp [x]
      ring
    _ = P_b*(p.blocks.card:ℝ)*∑ d ∈ Icc D J,x d := by rw [mul_sum]
    _ ≤ P_b*(p.blocks.card:ℝ)*
        (2*(D+3:ℝ)^(2*p.blocks.card)*(D.factorial:ℝ)/(g:ℝ)^D*(n+1:ℝ)^(D+1)) :=
      mul_le_mul_of_nonneg_left hscalar (by positivity)
    _ = _ := by ring

/-- The exact deep bound with the same source normalization P_b. This is a
finite actual allocation sum, not the final absorbed exponential estimate. -/
theorem literal_deep_from_weights {P : PsiTheory} (G : WeilPeterssonGeometry P)
    {k : ℕ} (p : CarrierPattern k) (g n h₀ a₀ R J : ℕ)
    (hg : 3 ≤ g) (hst : 3 ≤ 2*h₀+a₀+k) (hJ : 2*J ≤ ambientFactorialIndex g n)
    (P_b : ℝ) (hPb : 0 ≤ P_b)
    (hweight : ∀ q : ComplementaryAllocation p g n h₀ a₀,
      q.labeledWeight G ≤ P_b*
        (∏ C : p.Block,(q.factorialIndex C).factorial:ℝ)/
          ((ambientFactorialIndex g n).factorial:ℝ)*
        ((n.factorial:ℝ)/((a₀.factorial:ℝ)*∏ C : p.Block,(q.cusps C).factorial))) :
    patternDeepTail G p g n h₀ a₀ R J ≤
      P_b*(p.blocks.card+1:ℝ)^n*(ambientFactorialIndex g n+1:ℝ)^(2*p.blocks.card)/
        (Nat.choose (ambientFactorialIndex g n) J:ℝ) := by
  classical
  let T : ℝ := P_b*(p.blocks.card+1:ℝ)^n/(Nat.choose (ambientFactorialIndex g n) J:ℝ)
  have hT : 0 ≤ T := by dsimp [T];positivity
  have hpoint (q : ComplementaryAllocation p g n h₀ a₀) (hq : J<q.deficit) :
      q.labeledWeight G ≤ T := by
    have hl := carrier_multinomial_deep q
    have hf := allocation_factorial_deep_ratio q (by omega) hst hJ hq
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hf hPb) hl (by positivity) (by positivity)
    apply (hweight q).trans
    convert hm using 1 <;> dsimp [T] <;> push_cast <;> ring
  have hc : (Fintype.card (ComplementaryAllocation p g n h₀ a₀):ℝ) ≤
      (ambientFactorialIndex g n+1:ℝ)^(2*p.blocks.card) := by
    exact_mod_cast complementary_allocation_count p g n h₀ a₀ hg hst
  unfold patternDeepTail
  calc
    _ ≤ ∑ _q : ComplementaryAllocation p g n h₀ a₀,T := by
      apply sum_le_sum
      intro q _
      split_ifs with hq
      · exact hpoint q hq.2
      · exact hT
    _ = (Fintype.card (ComplementaryAllocation p g n h₀ a₀):ℝ)*T := by simp
    _ ≤ (ambientFactorialIndex g n+1:ℝ)^(2*p.blocks.card)*T :=
      mul_le_mul_of_nonneg_right hc hT
    _ = _ := by dsimp [T];ring

end WP.V5.Spectral.LiteralSkeletonProof
