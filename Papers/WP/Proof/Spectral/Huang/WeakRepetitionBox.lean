import Papers.WP.Proof.Spectral.Huang.Nonsimple.EdgeIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.PSeries

/-! A repetition of order ν restricts one actual edge coordinate by a factor 1/ν. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.RecordsProof
open Set MeasureTheory RetainedProof

def repetitionMass : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 2

private theorem mass_summable : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
  Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)

theorem one_le_repetitionMass : 1 ≤ repetitionMass := by
  have h := mass_summable.le_tsum 1 (fun n _ => by positivity)
  simpa [repetitionMass] using h

variable {k : ℕ} (p : CarrierPattern k) (e : p.Edge) (T : ℝ)

private def repeatBox (n : ℕ) : Set (p.Edge → ℝ) :=
  univ.pi (fun j => Icc 0 (2 * T * if j = e then (n : ℝ)⁻¹ else 1))

private theorem repeatBox_volume (n : ℕ) (hT : 0 ≤ T) :
    (volume (repeatBox p e T n)).toReal = (2 * T) ^ Fintype.card p.Edge * (n : ℝ)⁻¹ := by
  unfold repeatBox
  rw [volume_pi_pi, ENNReal.toReal_prod]
  have h (j : p.Edge) : 0 ≤ 2 * T * (if j = e then (n : ℝ)⁻¹ else 1) := by
    split <;> positivity
  simp only [Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (h _)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  simp

private def repeatCost (n : ℕ) : (p.Edge → ℝ) → ℝ :=
  (repeatBox p e T n).indicator (fun _ => 1 / (n : ℝ))

private theorem repeat_nonneg (n : ℕ) (y : p.Edge → ℝ) : 0 ≤ repeatCost p e T n y :=
  indicator_nonneg (fun _ _ => by positivity) _

private theorem repeat_integral (n : ℕ) (hT : 0 ≤ T) :
    Integrable (repeatCost p e T n) volume ∧
    (∫ y, repeatCost p e T n y) = (2 * T) ^ Fintype.card p.Edge * (1 / (n : ℝ) ^ 2) := by
  have hm : MeasurableSet (repeatBox p e T n) :=
    MeasurableSet.univ_pi (fun _ => measurableSet_Icc)
  have hf : volume (repeatBox p e T n) ≠ ⊤ := by
    rw [repeatBox, volume_pi_pi]
    exact ENNReal.prod_ne_top (fun _ _ => by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  unfold repeatCost
  rw [integrable_indicator_iff hm, integral_indicator hm, setIntegral_const, smul_eq_mul,
    measureReal_def, repeatBox_volume p e T n hT]
  refine ⟨integrableOn_const hf, ?_⟩
  rw [one_div, one_div, ← inv_pow]
  ring

def repeatedEdgeCost (y : p.Edge → ℝ) : ℝ := ∑' n : ℕ, repeatCost p e T n y

theorem repeatedEdgeCost_nonneg (y : p.Edge → ℝ) : 0 ≤ repeatedEdgeCost p e T y :=
  tsum_nonneg fun n => repeat_nonneg p e T n y

theorem repeatedEdgeCost_integral (hT : 0 < T) :
    Integrable (repeatedEdgeCost p e T) volume ∧
      (∫ y, repeatedEdgeCost p e T y) = (2 * T) ^ Fintype.card p.Edge * repetitionMass := by
  have hi := fun n => repeat_integral p e T n hT.le
  have hs : Summable (fun n : ℕ => ∫ y, ‖repeatCost p e T n y‖) := by
    simp_rw [Real.norm_of_nonneg (repeat_nonneg p e T _ _), fun n => (hi n).2]
    exact mass_summable.mul_left _
  have heq : (∫ y, repeatedEdgeCost p e T y) =
      (2 * T) ^ Fintype.card p.Edge * repetitionMass := by
    unfold repeatedEdgeCost repetitionMass
    rw [← integral_tsum_of_summable_integral_norm (fun n => (hi n).1) hs]
    simp_rw [fun n => (hi n).2, tsum_mul_left]
  refine ⟨Integrable.of_integral_ne_zero ?_, heq⟩
  rw [heq]
  exact (mul_pos (by positivity) (zero_lt_one.trans_le one_le_repetitionMass)).ne'

def repeatHarmonic (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊2 * T / x⌋₊, 1 / (n : ℝ)

theorem repeatHarmonic_nonneg (x : ℝ) : 0 ≤ repeatHarmonic T x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem repeatedEdgeCost_eq {y : p.Edge → ℝ} (hy : y ∈ edgeSupport p T) :
    repeatedEdgeCost p e T y = repeatHarmonic T (y e) := by
  have he := hy.1 e
  have hb := edgeSupport_subset_box p T hy
  have hx : 0 ≤ 2 * T := le_trans he.le (hb e (mem_univ e)).2
  have hm (n : ℕ) (hn : 0 < n) : y ∈ repeatBox p e T n ↔ n ≤ ⌊2 * T / y e⌋₊ := by
    have hn' : 0 < (n : ℝ) := by positivity
    rw [Nat.le_floor_iff (div_nonneg hx he.le), le_div_iff₀ he, mul_comm,
      ← le_div_iff₀ hn', div_eq_mul_inv]
    constructor
    · intro ht
      simpa using (ht e (mem_univ _)).2
    · intro h j _
      by_cases hj : j = e
      · subst j
        simpa using And.intro he.le h
      · simpa [hj] using hb j (mem_univ j)
  refine (tsum_eq_sum (s := Finset.Icc 1 ⌊2 * T / y e⌋₊) ?_).trans ?_
  · intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simp [repeatCost]
    · exact indicator_of_notMem (fun hy' => hn (Finset.mem_Icc.mpr ⟨hp, (hm n hp).mp hy'⟩)) _
  · apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp hn
    exact indicator_of_mem ((hm n h₁).mpr h₂) _

end WP.V5.Spectral.RecordsProof
