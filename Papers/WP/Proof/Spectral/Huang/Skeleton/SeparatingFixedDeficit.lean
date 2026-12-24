import Papers.WP.Proof.Spectral.Huang.Skeleton.AllGenusSeparatingPointwise
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.LiteralSeparatingProof
open WP WP.External Finset RawFollowup
/-- Both sharp literal separating bounds with a common B/kappa, allg>=2,
every cusp count and every positive deficit. No near-sector restriction. -/
theorem source_separating_pointwise_and_fibres (P : PsiTheory) (G : WeilPeterssonGeometry P) :
    ∃ B κ : ℝ, 2 ≤ B ∧ 0 < κ ∧
      ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, ∀ Θ : ℝ, 1 ≤ Θ →
      Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      (∀ q : SeparatingAllocation g n,
        separatingWeight G q 0 ≤ B*Θ*(Nat.choose n q.val.2:ℝ)/
          (separatingDeficit q:ℝ)/(Nat.choose (ambientFactorialIndex g n) (separatingDeficit q):ℝ)) ∧
      ∀ d : ℕ, 1 ≤ d →
        (∑q∈(univ:Finset (SeparatingAllocation g n)).filter
          (fun q=>separatingDeficit q=d),separatingWeight G q 0) ≤
          6*B*Θ*((n+1:ℝ)^(d+1)/(Nat.choose (ambientFactorialIndex g n) d:ℝ)) := by
  classical
  obtain ⟨B₀,κ,hB₀,hκ,h₀bound⟩ := separating_weight_binomial P G
  let B : ℝ := max 2 B₀
  have hB : 2 ≤ B := le_max_left _ _
  have hBB : B₀ ≤ B := le_max_right _ _
  have h : ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, ∀ q : SeparatingAllocation g n,
      ∀ Θ : ℝ, 1 ≤ Θ → Θ⁻¹ ≤ Real.exp (-κ*(n:ℝ)*((n:ℝ)+1)/(2*g)) →
      separatingWeight G q 0 ≤ B*Θ*(Nat.choose n q.val.2:ℝ)/
        (separatingDeficit q:ℝ)/(Nat.choose (ambientFactorialIndex g n) (separatingDeficit q):ℝ) := by
    intro g hg n q Θ hΘ hΘinv
    apply (h₀bound g hg n q Θ hΘ hΘinv).trans
    have hm := mul_le_mul_of_nonneg_right hBB
      (show 0 ≤ Θ*(Nat.choose n q.val.2:ℝ)/(separatingDeficit q:ℝ)/
        (Nat.choose (ambientFactorialIndex g n) (separatingDeficit q):ℝ) by positivity)
    convert hm using 1 <;> ring
  refine ⟨B,κ,hB,hκ,?_⟩
  intro g hg n Θ hΘ hΘinv
  refine ⟨fun q => h g hg n q Θ hΘ hΘinv,?_⟩
  intro d hd1
  let x : ℕ → ℝ := fun d => (n+1:ℝ)^(d+1)/(Nat.choose (ambientFactorialIndex g n) d:ℝ)
  change _ ≤ 6*B*Θ*x d
  have hdp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hsub : (∑q∈(univ:Finset (SeparatingAllocation g n)).filter
      (fun q => separatingDeficit q=d),separatingWeight G q 0) =
      ∑q:SeparatingDeficitAllocation g n d,separatingWeight G q.val 0 :=
    Finset.sum_subtype (p:=fun q : SeparatingAllocation g n => separatingDeficit q=d)
      (univ.filter (fun q : SeparatingAllocation g n => separatingDeficit q=d))
      (fun q => by simp) (fun q : SeparatingAllocation g n => separatingWeight G q 0)
  rw [hsub]
  have hp (q : SeparatingDeficitAllocation g n d) : separatingWeight G q.val 0 ≤
      B*Θ*(n+1:ℝ)^(d+1)/(d:ℝ)/(Nat.choose (ambientFactorialIndex g n) d:ℝ) := by
    have hh := h g hg n q.val Θ hΘ hΘinv
    have hl := separating_choose_near q.val
    rw [q.property] at hh hl
    exact hh.trans (by gcongr)
  have hcount : (Fintype.card (SeparatingDeficitAllocation g n d):ℝ) ≤ 2*(d+2:ℝ) := by
    exact_mod_cast separating_deficit_allocation_count g n d
  have hratio : 2*(d+2:ℝ)/(d:ℝ) ≤ 6 := (div_le_iff₀ hdp).mpr (by
    have hh : (1:ℝ) ≤ d := by exact_mod_cast hd1
    linarith)
  calc
    _ ≤ ∑_q:SeparatingDeficitAllocation g n d,
        B*Θ*(n+1:ℝ)^(d+1)/(d:ℝ)/(Nat.choose (ambientFactorialIndex g n) d:ℝ) :=
      sum_le_sum (fun q _ => hp q)
    _ = (Fintype.card (SeparatingDeficitAllocation g n d):ℝ)*
        (B*Θ*(n+1:ℝ)^(d+1)/(d:ℝ)/(Nat.choose (ambientFactorialIndex g n) d:ℝ)) := by simp
    _ ≤ (2*(d+2:ℝ))*(B*Θ*(n+1:ℝ)^(d+1)/(d:ℝ)/
        (Nat.choose (ambientFactorialIndex g n) d:ℝ)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = (2*(d+2:ℝ)/(d:ℝ))*(B*Θ*x d) := by dsimp [x]; ring
    _ ≤ 6*(B*Θ*x d) := mul_le_mul_of_nonneg_right hratio (by dsimp [x]; positivity)
    _ = _ := by ring
end WP.V5.Spectral.LiteralSeparatingProof
