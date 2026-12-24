import Papers.WP.Proof.HigherOrder.V5ActualSeparatingLowRow
import Papers.WP.Proof.HigherOrder.V5GevreyPathWeights

/-! The exact prescribed coordinate path of the retained separating
source. Its bounded-component support saves the entire path count. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set PowerSeries

def separatingLowCoordinatePathResidual (P : PsiTheory) (g : ℕ) (d : List ℕ) (Y : ℝ) (L : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
    (recursiveSeparatingWeightedLow P g ((beforeCoordinate d i t)[i]!) L ((beforeCoordinate d i t).eraseIdx i) Y -
      truncationValue (separatingSeries P Y (formalHierarchyJet P Y) (L - 1) ((beforeCoordinate d i t)[i]!)
        ((beforeCoordinate d i t).eraseIdx i)) L z)

lemma actual_separating_low_coordinate_exponential_row
    (P : PsiTheory) (σ₀ σ₁ A : ℝ) (hσ₀ : 0 < σ₀) (hσσ : σ₀ ≤ σ₁)
    (hA : 0 < A) (hgap : σ₁ + A < Real.log mergerKernelRadius) :
    ∃ C B M₀ : ℝ, 0 < C ∧ 2 ≤ B ∧ 2 ≤ M₀ ∧
      ∀ M : ℝ, M₀ ≤ M → ∀ a : ℝ, 0 < a → a ≤ A → ∀ L : ℕ, 2 ≤ L →
      ∀ E : ℕ → ℝ, (∀ q, 0 ≤ E q) →
      (∀ q : ℕ, 1 ≤ q → q < L → ∀ st : Fin 4,
        ExponentialRemainderStage P M A σ₁ st q (E q)) →
      ∀ g : ℕ, ∀ d : List ℕ, 1 ≤ d.length → Stable g d.length → 1 ≤ complexity g d.length →
      exponentialOrderScale M a d.length L / (complexity g d.length : ℝ) < 1 / 2 →
      ∀ Y ∈ Icc (0 : ℝ) y₀,
      |separatingLowCoordinatePathResidual P g d Y L (1 / (complexity g d.length : ℝ))| ≤
        C * exponentialOrderScale M a d.length L ^ L / (complexity g d.length : ℝ) ^ L *
          Real.exp ((σ₁ + a) * d.sum) *
          ((∑ k ∈ Finset.range L, if 2 ≤ k then B ^ k * E (L - k) else 0) + B ^ L) := by
  obtain ⟨C, B, M₀, hC, hB, hM₀, hrow⟩ := actual_separating_low_exponential_row P σ₀ σ₁ A hσ₀ hσσ hA hgap
  have hσ₁ : 0 < σ₁ := hσ₀.trans_le hσσ
  have hden : 0 < Real.exp σ₁ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hσ₁)
  refine ⟨C / (Real.exp σ₁ - 1), B, M₀, by positivity, hB, hM₀, ?_⟩
  intro M hM a ha haA L hL E hE hprev g d _hd hs hh hsmall Y hY
  let p := d.length
  let h : ℝ := complexity g p
  let Z := exponentialOrderScale M a p L
  let β := σ₁ + a
  let Q := (∑ k ∈ Finset.range L, if 2 ≤ k then B ^ k * E (L - k) else 0) + B ^ L
  let F := C * Z ^ L / h ^ L * Q
  have hM0 : 0 ≤ M := by linarith [hM₀.trans hM]
  have hZ0 : 0 ≤ Z := exponentialOrderScale_nonneg hM0 ha _ _
  have hh0 : 0 < h := by dsimp [h, p]; exact_mod_cast (show 0 < complexity g d.length by omega)
  have hQ : 0 ≤ Q := by
    apply add_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro k hk
    split_ifs
    · exact mul_nonneg (by positivity) (hE _)
    · exact le_rfl
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hp (i : ℕ) (hi : i ∈ Finset.range d.length) (t : ℕ) (_ht : t ∈ Finset.range d[i]!) :
      |recursiveSeparatingWeightedLow P g ((beforeCoordinate d i t)[i]!) L ((beforeCoordinate d i t).eraseIdx i) Y -
        truncationValue (separatingSeries P Y (formalHierarchyJet P Y) (L - 1) ((beforeCoordinate d i t)[i]!)
          ((beforeCoordinate d i t).eraseIdx i)) L (1 / h)| ≤ F * Real.exp (β * (beforeCoordinate d i t).sum) := by
    let v := beforeCoordinate d i t
    let tail := v.eraseIdx i
    have hvlen : v.length = p := beforeCoordinate_length d i t
    have hiV : i < v.length := by rw [hvlen]; exact Finset.mem_range.mp hi
    obtain ⟨hsum, hlen⟩ := sum_eraseIdx_component v i hiV
    have htail : tail.length + 1 = p := hlen.trans hvlen
    have hsumhead : (v[i]! :: tail).sum = v.sum := by simpa only [List.sum_cons] using hsum
    have hb := hrow M hM a ha haA L hL E hE hprev g v[i]! tail (by rwa [htail]) (by rwa [htail])
      (by simpa only [htail] using hsmall) Y hY
    rw [htail, hsumhead] at hb
    simpa only [F, β, Z, h, mul_assoc, mul_comm, mul_left_comm] using hb
  unfold separatingLowCoordinatePathResidual
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!,
      |recursiveSeparatingWeightedLow P g ((beforeCoordinate d i t)[i]!) L ((beforeCoordinate d i t).eraseIdx i) Y -
        truncationValue (separatingSeries P Y (formalHierarchyJet P Y) (L - 1) ((beforeCoordinate d i t)[i]!)
          ((beforeCoordinate d i t).eraseIdx i)) L (1 / h)| :=
      Finset.sum_le_sum (fun i hi => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ Finset.range d.length, ∑ t ∈ Finset.range d[i]!, F * Real.exp (β * (beforeCoordinate d i t).sum) :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun t ht => hp i hi t ht))
    _ = F * ∑ m ∈ Finset.range d.sum, Real.exp (β * m) := by
      rw [← coordinate_path_sum_by_degree d (fun m => Real.exp (β * m))]
      simp only [Finset.mul_sum]
    _ ≤ F * (Real.exp (β * d.sum) / (Real.exp σ₁ - 1)) :=
      mul_le_mul_of_nonneg_left (finite_exponential_sum_bound hσ₁ (by dsimp [β]; linarith) d.sum) hF
    _ = _ := by dsimp [F, β]; ring

#print axioms actual_separating_low_coordinate_exponential_row
end WP.HigherOrder.V5
