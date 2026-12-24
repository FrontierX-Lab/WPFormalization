import Papers.WP.Proof.Spectral.Huang.Skeleton.LiteralSkeletonSeven
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.LiteralCompleteProof
open WP WP.External Finset Real RawFollowup
/-- An ordinary expanded proposition for the literal seven numbered source
clauses. It is only a conclusion, never an extra premise of the final producer. -/
def NumberedSeven (P : PsiTheory) (G : WeilPeterssonGeometry P)
    (B κ : ℝ) (C : ℕ) : Prop :=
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
          if R+1 ≤ q.deficit  ∧  J<q.deficit then p.jacobian lengths*labeledBoundaryWeight G q lengths else 0)=0))

theorem numbered_seven_exists (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ (B κ : ℝ) (C : ℕ), 2 ≤ B ∧ 0 < κ ∧ 4 ≤ C ∧ NumberedSeven P G B κ C := by
  exact LiteralSkeletonProof.literal_tail_skeleton_seven P G

end WP.V5.Spectral.LiteralCompleteProof
