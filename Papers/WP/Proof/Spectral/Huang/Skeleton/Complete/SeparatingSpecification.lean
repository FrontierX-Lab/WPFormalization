import Papers.WP.Proof.Spectral.Huang.Skeleton.SeparatingFixedDeficit
import Papers.WP.Proof.Spectral.Huang.Skeleton.SeparatingPlainRatio
import Papers.WP.Proof.Spectral.Huang.Skeleton.SingletonDeepAndBinomial
import Papers.WP.Proof.Spectral.Huang.Identification.SeparatingBoundaryEnvelope
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.LiteralCompleteProof
open WP WP.External Finset Real RawFollowup

def SharpSeparatingData (P : PsiTheory) (G : WeilPeterssonGeometry P) (B κ : ℝ) : Prop :=
      ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, ∀ Θ : ℝ, 1 ≤ Θ →
      Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      (∀ q : SeparatingAllocation g n,
        separatingWeight G q 0 ≤ B*Θ*(Nat.choose n q.val.2:ℝ)/
          (separatingDeficit q:ℝ)/(Nat.choose (ambientFactorialIndex g n) (separatingDeficit q):ℝ)) ∧
      ∀ d : ℕ, 1 ≤ d →
        (∑q∈(univ:Finset (SeparatingAllocation g n)).filter
          (fun q=>separatingDeficit q=d),separatingWeight G q 0) ≤
          6*B*Θ*((n+1:ℝ)^(d+1)/(Nat.choose (ambientFactorialIndex g n) d:ℝ))

theorem sharp_separating_data_exists (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ B κ : ℝ, 2 ≤ B ∧ 0 < κ ∧ SharpSeparatingData P G B κ := by
  exact LiteralSeparatingProof.source_separating_pointwise_and_fibres P G

/-- Full appended source paragraph, including its literal boundary versions. -/
def AppendedSeparating (P : PsiTheory) (G : WeilPeterssonGeometry P) (B κ : ℝ) : Prop :=
  ∀ g n r J : ℕ, 1 ≤ r → SeparatingRawDomain g n r J →
    ∀ Θ : ℝ, 1 ≤ Θ → Θ⁻¹ ≤ exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
    let N := ambientFactorialIndex g n
    let Near : ℝ := 12*B*Θ*(r.factorial:ℝ)/(g:ℝ)^r*(n+1:ℝ)^(r+1)
    let Deep : ℝ := B*Θ*(g+1:ℝ)*2^n/(N.choose J:ℝ)
    (∀ q : SeparatingAllocation g n,
      separatingWeight G q 0 ≤ B*Θ*(Nat.choose n q.val.2:ℝ)/
        (separatingDeficit q:ℝ)/(N.choose (separatingDeficit q):ℝ)) ∧
    (∀ d : ℕ, 1 ≤ d →
      (∑q∈(univ:Finset (SeparatingAllocation g n)).filter (fun q=>separatingDeficit q=d),
        separatingWeight G q 0) ≤ 6*B*Θ*((n+1:ℝ)^(d+1)/(N.choose d:ℝ))) ∧
    (∀ d : ℕ, r ≤ d → d<J →
      ((n+1:ℝ)^(d+2)/(N.choose (d+1):ℝ))/((n+1:ℝ)^(d+1)/(N.choose d:ℝ)) ≤ 1/63) ∧
    separatingNearTail G g n r J ≤ Near ∧ separatingDeepTail G g n r J ≤ Deep ∧
    (64*(n+1:ℝ))^J ≤ (N.choose J:ℝ) ∧
    exp ((N:ℝ)*log (64*(n+1:ℝ))/(128*(n+1:ℝ))) ≤ (64*(n+1:ℝ))^J ∧
    (r:ℝ)*log g+log (g+1:ℝ)+(n:ℝ)*log 2 ≤ criticalDeepExponent g (n+1) r ∧
    (∀ x : ℝ, 0 ≤ x →
      (∀ q : SeparatingAllocation g n,
        separatingWeight G q x ≤ exp x*(B*Θ*(Nat.choose n q.val.2:ℝ)/
          (separatingDeficit q:ℝ)/(N.choose (separatingDeficit q):ℝ))) ∧
      (∀ d : ℕ, 1 ≤ d →
        (∑q∈(univ:Finset (SeparatingAllocation g n)).filter (fun q=>separatingDeficit q=d),
          separatingWeight G q x) ≤ exp x*(6*B*Θ*((n+1:ℝ)^(d+1)/(N.choose d:ℝ)))) ∧
      ((∑q:SeparatingAllocation g n,
        if r ≤ separatingDeficit q ∧ separatingDeficit q ≤ J then separatingWeight G q x else 0) ≤ exp x*Near) ∧
      ((∑q:SeparatingAllocation g n,
        if r ≤ separatingDeficit q ∧ J<separatingDeficit q then separatingWeight G q x else 0) ≤ exp x*Deep))

end WP.V5.Spectral.LiteralCompleteProof
