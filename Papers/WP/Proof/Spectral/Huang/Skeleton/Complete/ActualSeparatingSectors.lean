import Papers.WP.Proof.Spectral.Huang.Skeleton.Complete.SeparatingSpecification
import Papers.WP.Proof.Spectral.Huang.Skeleton.Complete.ExactSeparatingScalarSeries
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.LiteralCompleteProof
open WP WP.External Finset Real RawFollowup

lemma source_separating_genus (g n r J : ℕ) (hr : 1 ≤ r)
    (hd : SeparatingRawDomain g n r J) : 3 ≤ g := by
  have h1 : 128 ≤ 128*r := by omega
  have h2 : 128*r ≤ 128*r*(n+1) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 := hd.1
  omega

/-- The exact two actual finite sectors, constructed from the genuine sharp
pointwise/fibre data. The final source producer supplies that data itself. -/
theorem actual_separating_sectors_from_sharp (P : PsiTheory) (G : WeilPeterssonGeometry P)
    (B κ : ℝ) (hB : 2 ≤ B) (hdata : SharpSeparatingData P G B κ) :
    ∀ g : ℕ, 3 ≤ g → ∀ n r J : ℕ, 1 ≤ r → SeparatingRawDomain g n r J →
      ∀ Θ : ℝ, 1 ≤ Θ → Θ⁻¹ ≤ exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      separatingNearTail G g n r J ≤
        12*B*Θ*(r.factorial:ℝ)/(g:ℝ)^r*(n+1:ℝ)^(r+1) ∧
      separatingDeepTail G g n r J ≤
        B*Θ*(g+1:ℝ)*2^n/(Nat.choose (ambientFactorialIndex g n) J:ℝ) := by
  classical
  intro g hg n r J hr hd Θ hΘ hΘinv
  have hg3 : 3 ≤ g := hg
  obtain ⟨hpoint,hfixedSource⟩ := hdata g (by omega) n Θ hΘ hΘinv
  have hBT : 0 ≤ B*Θ := by positivity
  have hCJ : 0 < (Nat.choose (ambientFactorialIndex g n) J:ℝ) := by
    exact_mod_cast Nat.choose_pos (show J ≤ ambientFactorialIndex g n by
      have hj := hd.2.2.2.2.2.2.1; omega)
  constructor
  · let x : ℕ → ℝ := fun d => (n+1:ℝ)^(d+1)/(Nat.choose (ambientFactorialIndex g n) d:ℝ)
    have hfixed (d : ℕ) (hdi : d ∈ Icc r J) :
        (∑q∈(univ:Finset (SeparatingAllocation g n)).filter
          (fun q=>separatingDeficit q=d),separatingWeight G q 0) ≤ 6*B*Θ*x d :=
      hfixedSource d (hr.trans (mem_Icc.mp hdi).1)
    have hrew : separatingNearTail G g n r J =
        ∑d∈Icc r J,∑q∈(univ:Finset (SeparatingAllocation g n)).filter
          (fun q => separatingDeficit q=d),separatingWeight G q 0 := by
      rw [sum_fiberwise_eq_sum_filter]
      unfold separatingNearTail
      rw [sum_filter]
      simp only [mem_Icc]
    have hs : (∑d∈Icc r J,x d) ≤ 2*(r.factorial:ℝ)/(g:ℝ)^r*(n+1:ℝ)^(r+1) := by
      exact exact_separating_scalar_series g n r J hg3 hd

    rw [hrew]
    calc
      _ ≤ ∑d∈Icc r J,6*B*Θ*x d := sum_le_sum hfixed
      _ = (6*B*Θ)*(∑d∈Icc r J,x d) := (mul_sum ..).symm
      _ ≤ (6*B*Θ)*(2*(r.factorial:ℝ)/(g:ℝ)^r*(n+1:ℝ)^(r+1)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  · let A : ℝ := B*Θ/(Nat.choose (ambientFactorialIndex g n) J:ℝ)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hp (q : SeparatingAllocation g n) (hq : J < separatingDeficit q) :
        separatingWeight G q 0 ≤ A*(Nat.choose n q.val.2:ℝ) := by
      have hh := hpoint q
      have hd1 : (1:ℝ) ≤ separatingDeficit q := by exact_mod_cast separating_deficit_pos q
      have hdp : 0 < (separatingDeficit q:ℝ) := by linarith
      have hc := separating_deep_choose q hq
      have hcr : (Nat.choose (ambientFactorialIndex g n) J:ℝ) ≤
          (Nat.choose (ambientFactorialIndex g n) (separatingDeficit q):ℝ) := by exact_mod_cast hc
      have hdiv : B*Θ*(Nat.choose n q.val.2:ℝ)/(separatingDeficit q:ℝ) ≤
          B*Θ*(Nat.choose n q.val.2:ℝ) := (div_le_iff₀ hdp).mpr
        (le_mul_of_one_le_right (by positivity) hd1)
      calc
        _ ≤ _ := hh
        _ ≤ B*Θ*(Nat.choose n q.val.2:ℝ)/
            (Nat.choose (ambientFactorialIndex g n) (separatingDeficit q):ℝ) :=
          div_le_div_of_nonneg_right hdiv (Nat.cast_nonneg _)
        _ ≤ B*Θ*(Nat.choose n q.val.2:ℝ)/(Nat.choose (ambientFactorialIndex g n) J:ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hCJ hcr
        _ = _ := by dsimp [A]; ring
    unfold separatingDeepTail
    calc
      _ ≤ ∑q:SeparatingAllocation g n,A*(Nat.choose n q.val.2:ℝ) := by
        apply sum_le_sum
        intro q _
        split_ifs with hq
        · exact hp q hq.2
        · positivity
      _ = A*(∑q:SeparatingAllocation g n,(Nat.choose n q.val.2:ℝ)) := (mul_sum ..).symm
      _ ≤ A*((g+1:ℝ)*2^n) := mul_le_mul_of_nonneg_left (separating_choose_sum_bound g n) hA
      _ = _ := by dsimp [A]; ring
end WP.V5.Spectral.LiteralCompleteProof
