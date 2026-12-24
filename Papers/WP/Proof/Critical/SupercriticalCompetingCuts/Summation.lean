import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PositiveGenusUniform
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.CompetingCuts
open WP WP.V5.DenseGeometry

lemma genus_decay_sum (c : ℝ) (hc : 0 < c) (N : ℕ) :
    (∑ i ∈ Finset.range N, Real.exp (-c*(i:ℝ))) ≤ (1-Real.exp (-c))⁻¹ := by
  have hq0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hq1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs := hasSum_geometric_of_lt_one hq0 hq1
  have he (i : ℕ) : Real.exp (-c*(i:ℝ))=(Real.exp (-c))^i := by
    rw [←Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  exact (hs.summable.sum_le_tsum _ (fun i _ => pow_nonneg hq0 i)).trans_eq hs.tsum_eq

lemma positive_rank_exponential_sum (D A : ℝ) (hD : 0 ≤ D)
    (hA : 0 ≤ A) (hAD : A ≤ D) (N : ℕ) :
    (∑ t ∈ Finset.range N, A^(t+1)/((t+1).factorial:ℝ)) ≤ A*Real.exp D := by
  calc
    _ ≤ ∑ t ∈ Finset.range N, A*(D^t/(t.factorial:ℝ)) := by
      apply Finset.sum_le_sum
      intro t _ht
      rw [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      have hp : A^t ≤ D^t := pow_le_pow_left₀ hA hAD t
      have hfac : (0:ℝ) < t.factorial := by positivity
      calc
        _ = A*(A^t/(t.factorial:ℝ))/((t:ℝ)+1) := by field_simp
        _ ≤ A*(D^t/(t.factorial:ℝ))/1 := by
          gcongr
          linarith [Nat.cast_nonneg (α:=ℝ) t]
        _ = _ := div_one _
    _ = A*∑ t ∈ Finset.range N, D^t/(t.factorial:ℝ) := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hD N) hA

/-- Exact original smaller-genus indexing, with arbitrary cusp allocation
inside every summand and no truncation of the edge rank. -/
def positiveRankIntegralBound (P : PsiTheory) (g n r : ℕ) (u : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (g+1),
    if 1 ≤ i ∧ 1 ≤ g+1-r-i ∧ i+(g+1-r-i)+r=g+1 ∧
        complexity i r ≤ complexity (g+1-r-i) r then
      positiveGenusIntegralBound P g n i (g+1-r-i) r u else 0

/-- After summing EVERY admissible positive-genus pair at fixed r,
the constant is independent of r, g, n and the cut parameter. -/
theorem positive_rank_integral_uniform (P : PsiTheory) (M : ℝ) (hM : 0 < M) :
    ∃ D E u₀ : ℝ, 0 < D ∧ 0 < E ∧ 0 < u₀ ∧ u₀ ≤ 1 ∧
      ∃ g₀ n₀ : ℕ, 2 ≤ g₀ ∧ 2 ≤ n₀ ∧ ∀ g n : ℕ,
      g₀ ≤ g → n₀ ≤ n → (n:ℝ) ≤ M*(g:ℝ) →
      ∀ r : ℕ, 1 ≤ r → ∀ u ∈ Icc (0:ℝ) u₀,
      positiveRankIntegralBound P g n r u ≤
        E * (D*u^2)^r / (r.factorial:ℝ) / (g:ℝ) := by
  obtain ⟨D,c,u₀,hD,hc,hu₀,hu1,g₀,n₀,hg₀,hn₀,hbound⟩ :=
    positive_genus_integral_uniform P M hM
  let E : ℝ := (1-Real.exp (-c))⁻¹
  have hE : 0 < E := inv_pos.mpr (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by linarith)))
  refine ⟨D,E,u₀,hD,hE,hu₀,hu1,g₀,n₀,hg₀,hn₀,?_⟩
  intro g n hg hn hng r hr u hu
  have hgR : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  let K : ℝ := (D*u^2)^r/(r.factorial:ℝ)/(g:ℝ)
  have hK : 0 ≤ K := by dsimp [K];positivity
  have hiBound (i : ℕ) :
      (if 1 ≤ i ∧ 1 ≤ g+1-r-i ∧ i+(g+1-r-i)+r=g+1 ∧
          complexity i r ≤ complexity (g+1-r-i) r then
        positiveGenusIntegralBound P g n i (g+1-r-i) r u else 0) ≤
      K*Real.exp (-c*(i:ℝ)) := by
    split_ifs with hi
    · have ht := hbound g n hg hn hng i (g+1-r-i) r hi.1 hi.2.1 hr hi.2.2.1 hi.2.2.2 u hu
      have hchi : i ≤ complexity i r := by unfold complexity;omega
      have hchi1 : 1 ≤ complexity i r := hi.1.trans hchi
      have hchiR : (i:ℝ) ≤ (complexity i r:ℝ) := by exact_mod_cast hchi
      have hsq : 1 ≤ Real.sqrt (complexity i r:ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast hchi1)
      have he : Real.exp (-c*(complexity i r:ℝ)) ≤ Real.exp (-c*(i:ℝ)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      apply ht.trans
      apply mul_le_mul_of_nonneg_left _ hK
      exact (div_le_self (Real.exp_pos _).le hsq).trans he
    · positivity
  calc
    _ ≤ ∑ i ∈ Finset.range (g+1), K*Real.exp (-c*(i:ℝ)) :=
      Finset.sum_le_sum (fun i _ => hiBound i)
    _ = K*∑ i ∈ Finset.range (g+1), Real.exp (-c*(i:ℝ)) := (Finset.mul_sum ..).symm
    _ ≤ K*E := mul_le_mul_of_nonneg_left (genus_decay_sum c hc (g+1)) hK
    _ = _ := by dsimp [K];ring

end WP.V5.CompetingCuts
