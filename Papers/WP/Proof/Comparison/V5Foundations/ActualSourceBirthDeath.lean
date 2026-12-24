import Papers.WP.Proof.Comparison.V5Foundations.ActualComparisonWalk
import Papers.WP.Proof.Comparison.V5Foundations.ActualZeroPivotBirthDeath
import Papers.WP.Proof.Comparison.V5Foundations.ActualComparisonWalkDefinitions
import Papers.WP.Proof.Comparison.LowerProof
/-! Full printed H27 scope. The all-zero singleton extension in the old
initialized head is intentionally neither assumed nor asserted here. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsBirthDeathProof
open Set
open WP.V5.Task2.Foundations

lemma actual_state_birth_death_layer (x : ComparisonState)
    (hcase : 0 < x.pivot ∨ 2 ≤ x.zeroCount) (l : ℕ) :
    (x.zeroCount:ℝ)*birthLayer x.pivot x.tail l ≤ 4*deathLayer x.pivot x.tail l := by
  rcases x.pivot_choice with hp|⟨hp0,hd⟩
  · simpa only [x.pivot_zeros] using positive_birth_death_layer x.pivot x.tail l hp
  · have hZ : 2 ≤ x.zeroCount := by rcases hcase with hp|hZ;omega;exact hZ
    have hc : zeros (0::x.tail)=x.zeroCount := by simpa only [hp0] using x.pivot_zeros
    rw [hp0]
    simpa only [hc] using zero_birth_death_layer x.tail hd l (by rw [hc];exact hZ)

theorem source_zero_birth_death_comparison (Y : ℝ) (hY : Y ∈ Icc 0 y₀)
    (x : ComparisonState) (hx : ¬ x.terminal) (hZ : 1 ≤ x.zeroCount)
    (hcase : 0 < x.pivot ∨ 2 ≤ x.zeroCount) :
    (∑ i, if x.zeroCount < (x.linearChild i).zeroCount then
      linearProbability Y x i else 0) ≤
      4*(∑ i, if (x.linearChild i).zeroCount < x.zeroCount then
        linearProbability Y x i else 0)/(x.zeroCount:ℝ) := by
  let B : ℝ := ∑ i, x.linearWeight Y i*
    (if x.zeroCount < (x.linearChild i).zeroCount then 1 else 0)
  let D : ℝ := ∑ i, x.linearWeight Y i*
    (if (x.linearChild i).zeroCount < x.zeroCount then 1 else 0)
  have hB : B=∑ l ∈ Finset.range (x.linearDeficit+1),
      x.linearLayerWeight Y l*birthLayer x.pivot x.tail l := by
    have he := x.linear_sum_flatten Y hx (fun _ ds => if x.zeroCount < zeros ds then (1:ℝ) else 0)
    dsimp only [B,birthLayer,eventLayer]
    rw [x.pivot_zeros]
    exact he
  have hD : D=∑ l ∈ Finset.range (x.linearDeficit+1),
      x.linearLayerWeight Y l*deathLayer x.pivot x.tail l := by
    have he := x.linear_sum_flatten Y hx (fun _ ds => if zeros ds < x.zeroCount then (1:ℝ) else 0)
    dsimp only [D,deathLayer,eventLayer]
    rw [x.pivot_zeros]
    exact he
  have hraw : (x.zeroCount:ℝ)*B ≤ 4*D := by
    rw [hB,hD,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    have hw : 0 ≤ x.linearLayerWeight Y l := by
      rw [x.linearLayerWeight_eq_coef Y l]
      exact linearLowerCoef_nonneg Y hY x.genus x.pivot x.tail (x.nonterminal_genus hx) l
    have he := mul_le_mul_of_nonneg_left (actual_state_birth_death_layer x hcase l) hw
    nlinarith
  have hBN : (∑ i, if x.zeroCount < (x.linearChild i).zeroCount then
      linearProbability Y x i else 0)=B/linearMass Y x := by
    calc _ = ∑ i, (x.linearWeight Y i*
              (if x.zeroCount < (x.linearChild i).zeroCount then 1 else 0))/linearMass Y x := by
                apply Finset.sum_congr rfl
                intro i hi
                by_cases he : x.zeroCount < (x.linearChild i).zeroCount <;> simp [he,linearProbability]
         _ = _ := by dsimp only [B];rw [Finset.sum_div]
  have hDN : (∑ i, if (x.linearChild i).zeroCount < x.zeroCount then
      linearProbability Y x i else 0)=D/linearMass Y x := by
    calc _ = ∑ i, (x.linearWeight Y i*
              (if (x.linearChild i).zeroCount < x.zeroCount then 1 else 0))/linearMass Y x := by
                apply Finset.sum_congr rfl
                intro i hi
                by_cases he : (x.linearChild i).zeroCount < x.zeroCount <;> simp [he,linearProbability]
         _ = _ := by dsimp only [D];rw [Finset.sum_div]
  have hmass : 0 < linearMass Y x :=
    (Real.exp_pos _).trans_le (x.linear_weight_mass_lower Y hY hx)
  have hZp : (0:ℝ) < x.zeroCount := by exact_mod_cast (show 0 < x.zeroCount by omega)
  rw [hBN,hDN]
  apply (le_div_iff₀ hZp).mpr
  calc (B/linearMass Y x)*(x.zeroCount:ℝ) = ((x.zeroCount:ℝ)*B)/linearMass Y x := by ring
       _ ≤ (4*D)/linearMass Y x := div_le_div_of_nonneg_right hraw hmass.le
       _ = _ := by ring

end WP.V5.FoundationsBirthDeathProof
