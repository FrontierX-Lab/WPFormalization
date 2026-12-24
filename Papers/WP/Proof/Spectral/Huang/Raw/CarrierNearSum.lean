import Papers.WP.Proof.Spectral.Huang.Raw.CarrierPointwise
import Papers.WP.Proof.Spectral.Huang.Raw.RecordCount

noncomputable section
namespace WP.V5.Spectral.RawFollowup
open WP WP.External Finset

/-- The actual near tail is bounded by the exact scalar x_d series. All
pointwise WP and record-count estimates are proved, not hypotheses. -/
theorem pattern_near_scalar_domination (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ B κ : ℝ, 2 ≤ B ∧ 0 < κ ∧ ∃ g₀ : ℕ, 3 ≤ g₀ ∧
      ∀ g ≥ g₀, ∀ n h₀ a₀ k R J : ℕ, 3 ≤ 2*h₀+a₀+k →
      RawTailDomain g n (carrierComplexity h₀ a₀ k) R J →
      ∀ p : CarrierPattern k, ∀ Θ : ℝ, 1 ≤ Θ →
      Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      patternNearTail G p g n h₀ a₀ R J ≤
        Θ*B^(p.blocks.card+2)*((carrierComplexity h₀ a₀ k-1).factorial:ℝ)*(p.blocks.card:ℝ)*
          ∑ d ∈ Icc (max (carrierComplexity h₀ a₀ k) (R+1)) J,
            (n+1:ℝ)^(d+1)*(d+3:ℝ)^(2*p.blocks.card)/
              (Nat.choose (ambientFactorialIndex g n) d:ℝ) := by
  classical
  obtain ⟨B,κ,hB,hκ,g₀,hg₀,h⟩ := carrier_near_weight_bound P G
  refine ⟨B,κ,hB,hκ,max 3 g₀,by omega,?_⟩
  intro g hg n h₀ a₀ k R J hst hd p Θ hΘ hΘinv
  have hg3 : 3 ≤ g := by omega
  let D := max (carrierComplexity h₀ a₀ k) (R+1)
  let A : ℝ := Θ*B^(p.blocks.card+2)*((carrierComplexity h₀ a₀ k-1).factorial:ℝ)
  let x : ℕ → ℝ := fun d => (n+1:ℝ)^(d+1)*(d+3:ℝ)^(2*p.blocks.card)/
    (Nat.choose (ambientFactorialIndex g n) d:ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsum (d : ℕ) (hdI : d ∈ Icc D J) :
      (∑q ∈ (univ : Finset (ComplementaryAllocation p g n h₀ a₀)).filter
        (fun q => q.deficit=d), q.labeledWeight G) ≤ A*(p.blocks.card:ℝ)*x d := by
    have hsub : (∑q ∈ (univ : Finset (ComplementaryAllocation p g n h₀ a₀)).filter
        (fun q => q.deficit=d),q.labeledWeight G) =
        ∑q : DeficitAllocation p g n h₀ a₀ d,q.val.labeledWeight G :=
      Finset.sum_subtype (p:=fun q : ComplementaryAllocation p g n h₀ a₀ => q.deficit=d)
        (univ.filter (fun q : ComplementaryAllocation p g n h₀ a₀ => q.deficit=d))
        (fun q => by simp) (fun q : ComplementaryAllocation p g n h₀ a₀ => q.labeledWeight G)
    rw [hsub]
    have hdJ : d ≤ J := (mem_Icc.mp hdI).2
    have hdN : 2*d ≤ ambientFactorialIndex g n := by
      have hj := hd.2.2.2.2.2.2.1
      omega
    have hpoint (q : DeficitAllocation p g n h₀ a₀ d) : q.val.labeledWeight G ≤
        A*(n+1:ℝ)^(d+1)/(Nat.choose (ambientFactorialIndex g n) d:ℝ) := by
      have hh := h g (by omega) n h₀ a₀ k hst p q.val (by rw [q.property]; exact hdN)
        Θ hΘ hΘinv
      simpa only [q.property,A] using hh
    have hc := deficit_allocation_count p g n h₀ a₀ d (by omega) hst
    have hcr : (Fintype.card (DeficitAllocation p g n h₀ a₀ d):ℝ) ≤
        (p.blocks.card:ℝ)*(d+3:ℝ)^(2*p.blocks.card) := by exact_mod_cast hc
    calc
      _ ≤ ∑_q : DeficitAllocation p g n h₀ a₀ d,
          A*(n+1:ℝ)^(d+1)/(Nat.choose (ambientFactorialIndex g n) d:ℝ) :=
        sum_le_sum (fun q _ => hpoint q)
      _ = (Fintype.card (DeficitAllocation p g n h₀ a₀ d):ℝ)*
          (A*(n+1:ℝ)^(d+1)/(Nat.choose (ambientFactorialIndex g n) d:ℝ)) := by simp
      _ ≤ ((p.blocks.card:ℝ)*(d+3:ℝ)^(2*p.blocks.card))*
          (A*(n+1:ℝ)^(d+1)/(Nat.choose (ambientFactorialIndex g n) d:ℝ)) :=
        mul_le_mul_of_nonneg_right hcr (by positivity)
      _ = _ := by dsimp [x]; ring
  have hrewrite : patternNearTail G p g n h₀ a₀ R J =
      ∑d∈Icc D J, ∑q∈(univ : Finset (ComplementaryAllocation p g n h₀ a₀)).filter
        (fun q => q.deficit=d),q.labeledWeight G := by
    rw [sum_fiberwise_eq_sum_filter]
    unfold patternNearTail
    rw [sum_filter]
    apply sum_congr rfl
    intro q _
    have hmin := deficit_ge_carrier q (by omega) hst
    have he : (R+1 ≤ q.deficit ∧ q.deficit ≤ J) ↔ q.deficit ∈ Icc D J := by
      simp only [mem_Icc,D,max_le_iff]
      omega
    simp only [he]
  rw [hrewrite]
  calc
    _ ≤ ∑d∈Icc D J,A*(p.blocks.card:ℝ)*x d := sum_le_sum hsum
    _ = _ := by rw [mul_sum]

end WP.V5.Spectral.RawFollowup
