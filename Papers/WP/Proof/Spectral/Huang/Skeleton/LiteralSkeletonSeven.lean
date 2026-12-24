import Papers.WP.Proof.Spectral.Huang.Skeleton.LiteralActualSectorSums
import Papers.WP.Proof.Spectral.Huang.Skeleton.SingletonDeepAndBinomial
import Papers.WP.Proof.Spectral.Huang.Skeleton.LiteralBoundaryTransfer
import Papers.WP.Proof.Spectral.Huang.Scalar.LiteralPrefactorBudget
import Papers.WP.Proof.Spectral.Huang.Scalar.LiteralNearFactorialBudget
import Papers.WP.Proof.Spectral.Huang.Classical.PatternCountClassical

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace WP.V5.Spectral.LiteralSkeletonProof
open WP WP.External Finset RawFollowup Real

/-- Literal source J.4(i)--(vii), with common B,kappa,C before all source
parameters. The appended separating paragraph is a separate obligation. -/
theorem literal_tail_skeleton_seven (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ (B κ : ℝ) (C : ℕ), 2 ≤ B  ∧  0<κ  ∧  4 ≤ C  ∧ 
      ∀ g n h₀ a₀ k R J : ℕ, 3 ≤ 2*h₀+a₀+k  → 
      RawTailDomain g n (carrierComplexity h₀ a₀ k) R J  → 
      ∀ p : CarrierPattern k, ∀ Θ : ℝ, 1 ≤ Θ  → 
      Θ⁻¹ ≤ exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g))  → 
      let m := carrierComplexity h₀ a₀ k
      let t := R+m+1
      let D := max m (R+1)
      let N := ambientFactorialIndex g n
      let b := p.blocks.card
      let P_b : ℝ := Θ*B^(b+2)*sqrt (b:ℝ)*((m-1).factorial:ℝ)
      let x : ℕ → ℝ := fun d => (n+1:ℝ)^(d+1)*(d+3:ℝ)^(2*b)/(N.choose d:ℝ)
      let Near : ℝ := 2*P_b*(b:ℝ)*(D+3:ℝ)^(2*b)*(D.factorial:ℝ)/(g:ℝ)^D*(n+1:ℝ)^(D+1)
      let Deep : ℝ := P_b*(b+1:ℝ)^n*(N+1:ℝ)^(2*b)/(N.choose J:ℝ)
      (∀ q : ComplementaryAllocation p g n h₀ a₀,
        q.labeledWeight G  ≤  P_b*(∏ i : p.Block,(q.factorialIndex i).factorial:ℝ)/
          (N.factorial:ℝ)*((n.factorial:ℝ)/((a₀.factorial:ℝ)*∏i:p.Block,(q.cusps i).factorial)))  ∧ 
      ((∀ q : ComplementaryAllocation p g n h₀ a₀,
        n-q.cusps (largestBlock q) ≤ q.deficit+1  ∧ 
        (n.factorial:ℝ)/((a₀.factorial:ℝ)*∏i:p.Block,(q.cusps i).factorial) ≤ 
          min ((n+1:ℝ)^(q.deficit+1)) ((b+1:ℝ)^n))  ∧ 
        ∀ d : ℕ, (∑q∈(univ:Finset (ComplementaryAllocation p g n h₀ a₀)).filter
          (fun q=>q.deficit=d),q.labeledWeight G)  ≤  P_b*(b:ℝ)*x d)  ∧ 
      ((∀ d : ℕ, D ≤ d  →  d<J  →  x (d+1)/x d ≤ exp 2/63  ∧  exp 2/63<1/2)  ∧ 
        patternNearTail G p g n h₀ a₀ R J ≤ Near)  ∧ 
      ((2 ≤ b  →  patternDeepTail G p g n h₀ a₀ R J ≤ Deep)  ∧ 
        (64*(n+1:ℝ))^J ≤ (N.choose J:ℝ)  ∧ 
        exp ((N:ℝ)*log (64*(n+1:ℝ))/(128*(n+1:ℝ))) ≤ (64*(n+1:ℝ))^J  ∧ 
        (b=1  →  patternDeepTail G p g n h₀ a₀ R J=0))  ∧ 
      ((R+1:ℝ)*log g+(n:ℝ)*log (b+1:ℝ)+2*(b:ℝ)*log (N+1:ℝ) ≤ 
        4*(t:ℝ)*log g+(n+1:ℝ)*log (2*(t:ℝ))+3*(t:ℝ)*log 4)  ∧ 
      ((Fintype.card (CarrierPattern k) ≤ (4*t)^(4*t))  ∧ 
        B^(b+2)*sqrt (b:ℝ)*((m-1).factorial:ℝ) ≤ ((C*t:ℕ):ℝ)^(3*t)  ∧ 
        (2*b:ℝ)*(D+3:ℝ)^(2*b)*(D.factorial:ℝ) ≤ ((2*t:ℕ):ℝ)^(5*t))  ∧ 
      (∀ lengths : Fin k → ℝ, (∀i,0 ≤ lengths i)  → 
        let Λ := ∑i,lengths i
        let F : ℝ := (1+Λ)^k*exp Λ
        (∀ q : ComplementaryAllocation p g n h₀ a₀,
          p.jacobian lengths*labeledBoundaryWeight G q lengths  ≤ 
            F*(P_b*(∏ i : p.Block,(q.factorialIndex i).factorial:ℝ)/
              (N.factorial:ℝ)*((n.factorial:ℝ)/((a₀.factorial:ℝ)*∏i:p.Block,(q.cusps i).factorial))))  ∧ 
        (∀ d : ℕ, (∑q∈(univ:Finset (ComplementaryAllocation p g n h₀ a₀)).filter
          (fun q=>q.deficit=d),p.jacobian lengths*labeledBoundaryWeight G q lengths) ≤ F*(P_b*(b:ℝ)*x d))  ∧ 
        ((∑q:ComplementaryAllocation p g n h₀ a₀,
          if R+1 ≤ q.deficit  ∧  q.deficit ≤ J then p.jacobian lengths*labeledBoundaryWeight G q lengths else 0) ≤ F*Near)  ∧ 
        ((∑q:ComplementaryAllocation p g n h₀ a₀,
          if R+1 ≤ q.deficit  ∧  J<q.deficit then p.jacobian lengths*labeledBoundaryWeight G q lengths else 0) ≤ F*Deep)  ∧ 
        (b=1  →  (∑q:ComplementaryAllocation p g n h₀ a₀,
          if R+1 ≤ q.deficit  ∧  J<q.deficit then p.jacobian lengths*labeledBoundaryWeight G q lengths else 0)=0)) := by
  classical
  obtain ⟨B,κ,hB,hκ,hweights⟩ := AllGenusWeightProof.source_labeled_and_deficit_weights P G
  obtain ⟨C,hC,hbudget⟩ := literal_prefactor_budget_exists B hB
  refine ⟨B,κ,C,hB,hκ,hC,?_⟩
  intro g n h₀ a₀ k R J hst hd p Θ hΘ hΘinv
  let m := carrierComplexity h₀ a₀ k
  let t := R+m+1
  let D := max m (R+1)
  let N := ambientFactorialIndex g n
  let b := p.blocks.card
  let P_b : ℝ := Θ*B^(b+2)*sqrt (b:ℝ)*((m-1).factorial:ℝ)
  let x : ℕ → ℝ := fun d => (n+1:ℝ)^(d+1)*(d+3:ℝ)^(2*b)/(N.choose d:ℝ)
  let Near : ℝ := 2*P_b*(b:ℝ)*(D+3:ℝ)^(2*b)*(D.factorial:ℝ)/(g:ℝ)^D*(n+1:ℝ)^(D+1)
  let Deep : ℝ := P_b*(b+1:ℝ)^n*(N+1:ℝ)^(2*b)/(N.choose J:ℝ)
  have hm : 1 ≤ m := by dsimp [m,carrierComplexity];omega
  have ht : 2 ≤ t := by dsimp [t];omega
  have hk : k ≤ m+2 := by dsimp [m,carrierComplexity];omega
  have hb : b ≤ m+2 := (RawUpper.pattern_blocks_card_le p).trans hk
  have hkT : k ≤ t+1 := by dsimp [t];omega
  have hg : 3 ≤ g := by
    have h1 : 128 ≤ 128*(R+m+1) := by omega
    have h2 : 128*(R+m+1) ≤ 128*(R+m+1)*(n+1) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 := hd.1
    change 128*(R+m+1)*(n+1) ≤ g at h3
    omega
  have hPb : 0 ≤ P_b := by dsimp [P_b];positivity
  obtain ⟨hI,hII,hfibre⟩ := hweights g (by omega) n h₀ a₀ k hst p Θ hΘ hΘinv
  have hfibre' (d:ℕ) :
      (∑q∈(univ:Finset (ComplementaryAllocation p g n h₀ a₀)).filter
        (fun q=>q.deficit=d),q.labeledWeight G) ≤ P_b*(b:ℝ)*x d := by
    convert hfibre d using 1
    dsimp [P_b,b,x,N,m]
    ring
  have hnear : patternNearTail G p g n h₀ a₀ R J ≤ Near :=
    literal_near_from_fibres G p g n h₀ a₀ R J hg hst hd P_b hPb hfibre
  have hdeep : patternDeepTail G p g n h₀ a₀ R J ≤ Deep :=
    literal_deep_from_weights G p g n h₀ a₀ R J hg hst hd.2.2.2.2.2.2.1 P_b hPb hI
  have hbin := exact_deep_binomial_chain g n m R J hd
  have hsingleton : b=1  →  patternDeepTail G p g n h₀ a₀ R J=0 := by
    intro hb1
    exact singleton_deep_tail_eq_zero G p g n h₀ a₀ R J (by omega) hst hb1 (by
      have hj := hd.2.2.2.2.1
      change R+m+1 ≤ J at hj
      omega)
  refine ⟨hI,⟨fun q=>⟨(hII q).1,(hII q).2.1⟩,hfibre'⟩,⟨?_,hnear⟩,
    ⟨fun _=>hdeep,hbin.1,hbin.2,hsingleton⟩,?_,⟨?_,hbudget m R b hm hb,?_⟩,?_⟩
  · intro d hDd hdJ
    have hr := literal_near_ratio_source_domain g n m R J b d hb hd hDd hdJ
    refine ⟨?_,hr.2⟩
    convert hr.1 using 1
    dsimp [x,N]
    push_cast
    ring
  · exact RawUpper.raw_pattern_log_cost g n h₀ a₀ k R J hg hst hd p
  · have hbase : k+1 ≤ 4*t := by omega
    have hexp : 2*k ≤ 4*t := by omega
    exact (RetainedProof.classical_carrier_pattern_count k).trans
      ((Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right (by omega) hexp))
  · convert literal_near_factorial_budget m R b hm hb using 1
    dsimp [b,m,D]
    push_cast
    ring
  · intro lengths hlengths
    dsimp only
    let F : ℝ := (1+∑i,lengths i)^k*exp (∑i,lengths i)
    have hLambda : 0 ≤ ∑i,lengths i := sum_nonneg (fun i _ => hlengths i)
    have hF : 0 ≤ F := by dsimp [F];positivity
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro q
      exact (actual_boundary_weight_multiplier G q hst lengths hlengths).trans
        (mul_le_mul_of_nonneg_left (hI q) hF)
    · intro d
      exact (actual_boundary_finite_sum_multiplier G hst lengths hlengths
        ((univ:Finset (ComplementaryAllocation p g n h₀ a₀)).filter (fun q=>q.deficit=d))).trans
        (mul_le_mul_of_nonneg_left (hfibre' d) hF)
    · exact (actual_boundary_near_multiplier G p g n h₀ a₀ R J hst lengths hlengths).trans
        (mul_le_mul_of_nonneg_left hnear hF)
    · exact (actual_boundary_deep_multiplier G p g n h₀ a₀ R J hst lengths hlengths).trans
        (mul_le_mul_of_nonneg_left hdeep hF)
    · intro hb1
      apply sum_eq_zero
      intro q _
      have hdef := singleton_actual_deficit q (by omega) hst hb1
      have hj := hd.2.2.2.2.1
      change R+m+1 ≤ J at hj
      have hnot : ¬(R+1 ≤ q.deficit  ∧  J<q.deficit) := by dsimp [m] at *;omega
      exact ite_eq_right hnot

end WP.V5.Spectral.LiteralSkeletonProof
