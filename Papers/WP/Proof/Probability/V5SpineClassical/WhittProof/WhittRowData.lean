import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.WeightedGaussianEndpoints
import Papers.WP.Proof.Probability.V5SpineClassicalProposal.WhittTarget
import Papers.WP.Proof.Spectral.CriticalMatching.CriticalSplit.ConstantProbability

/-! Read the exact Whitt martingale, clock and bracket in finite-row form. -/

noncomputable section
namespace WP.Probability.SpineClassical
open MeasureTheory ProbabilityTheory Set Filter Finset SpineClassicalProposal
open scoped Topology

def scaledWhittIndex (n : ℕ) (t : ℝ) : ℕ := ⌊((n+1:ℕ):ℝ)*t⌋₊

def scaledWhittRow {Ω : Type} (D : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range k,D i ω)/Real.sqrt ((n+1:ℕ):ℝ)

lemma scaledWhittRow_at_time {Ω : Type} (D : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    scaledWhittRow D n (scaledWhittIndex n t) ω = scaledSum D n t ω := rfl

@[simp] lemma scaledWhittIndex_zero (n : ℕ) : scaledWhittIndex n 0 = 0 := by
  simp [scaledWhittIndex]

@[simp] lemma scaledWhittIndex_one (n : ℕ) : scaledWhittIndex n 1 = n+1 := by
  rw [scaledWhittIndex,mul_one,Nat.floor_natCast]

lemma scaledWhittIndex_mono (n : ℕ) : Monotone (scaledWhittIndex n) := fun _ _ h =>
  Nat.floor_le_floor (mul_le_mul_of_nonneg_left h (by positivity))

lemma scaledWhittIndex_min (n : ℕ) (s t : ℝ) :
    scaledWhittIndex n (min s t) = min (scaledWhittIndex n s) (scaledWhittIndex n t) := by
  rcases le_total s t with h | h
  · rw [min_eq_left h,min_eq_left (scaledWhittIndex_mono n h)]
  · rw [min_eq_right h,min_eq_right (scaledWhittIndex_mono n h)]

lemma scaledWhittRow_zero {Ω : Type} (D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    scaledWhittRow D n 0 ω = 0 := by simp [scaledWhittRow]

lemma scaledWhittRow_increment {Ω : Type} (D : ℕ → Ω → ℝ) (n i : ℕ) (ω : Ω) :
    rowIncrement (scaledWhittRow D n) i ω = D i ω/Real.sqrt ((n+1:ℕ):ℝ) := by
  simp only [rowIncrement,scaledWhittRow,sum_range_succ,add_div,add_sub_cancel_left]

lemma scaledWhittRow_optional_bracket {Ω : Type} (D : ℕ → Ω → ℝ) (n : ℕ) (t : ℝ) (ω : Ω) :
    rowOptionalBracket (scaledWhittRow D n) (scaledWhittIndex n t) ω = scaledBracket D n t ω := by
  simp only [rowOptionalBracket,scaledBracket,scaledWhittIndex,scaledWhittRow_increment,div_pow,
    Real.sq_sqrt (Nat.cast_nonneg (n+1)),sum_div]

theorem martingale_scaledWhittRow {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)} (D : ℕ → Ω → ℝ) (n : ℕ)
    (h : Martingale (fun k ω => ∑ i ∈ range k,D i ω) ℱ μ) :
    Martingale (scaledWhittRow D n) ℱ μ := by
  have he : scaledWhittRow D n = (Real.sqrt ((n+1:ℕ):ℝ))⁻¹ • (fun k ω => ∑ i ∈ range k,D i ω) := by
    funext k ω
    simp only [scaledWhittRow,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  rw [he]
  exact h.smul _

theorem scaledWhittRow_max_jump {Ω : Type} (D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    0 ≤ scaledMaxJump D n 1 ω ∧
      ∀ i < n+1, |rowIncrement (scaledWhittRow D n) i ω| ≤ scaledMaxJump D n 1 ω := by
  have hBounded : BddAbove (insert 0 ((fun i : ℕ => |D i ω|) '' (↑(range (n+1)) : Set ℕ))) :=
    (Set.Finite.insert _ ((range (n+1)).finite_toSet.image _)).bddAbove
  have hS : 0 < Real.sqrt ((n+1:ℕ):ℝ) := by positivity
  have hN : ⌊((n+1:ℕ):ℝ)*1⌋₊ = n+1 := by rw [mul_one,Nat.floor_natCast]
  unfold scaledMaxJump
  rw [hN]
  refine ⟨div_nonneg (le_csSup hBounded (mem_insert _ _)) hS.le,?_⟩
  intro i hi
  rw [scaledWhittRow_increment,abs_div,abs_of_pos hS]
  exact div_le_div_of_nonneg_right (le_csSup hBounded
    (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (mem_range.mpr hi)))) hS.le

theorem whitt_optional_bracket_concentrates {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : (n : ℕ) → Filtration ℕ (inferInstance : MeasurableSpace (Ω n)))
    (D : (n : ℕ) → ℕ → Ω n → ℝ)
    (hM : ∀ n, Martingale (fun k ω => ∑ i ∈ range k,D n i ω) (F n) (μ n))
    (σ : ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hV : ∀ t : ℝ, 0 < t → WP.Probability.LawConverges μ (fun n => scaledBracket (D n) n t)
      (Measure.dirac ()) (fun _ : Unit => σ^2*t)) :
    RowConcentrates μ (fun n => rowOptionalBracket (scaledWhittRow (D n) n) (scaledWhittIndex n t))
      (σ^2*t) := by
  rcases eq_or_lt_of_le ht with h | h
  · subst t
    have he : (fun n => rowOptionalBracket (scaledWhittRow (D n) n) (scaledWhittIndex n 0)) =
        fun n (_ : Ω n) => 0 := by
      funext n ω
      simp only [scaledWhittIndex_zero,rowOptionalBracket,range_zero,sum_empty]
    rw [he,mul_zero]
    exact RowConcentrates.constant 0
  let W (n : ℕ) := rowOptionalBracket (scaledWhittRow (D n) n) (scaledWhittIndex n t)
  have hEq (n : ℕ) : W n = scaledBracket (D n) n t := funext (scaledWhittRow_optional_bracket (D n) n t)
  have hMeas (n : ℕ) : Measurable (W n) :=
    (rowOptionalBracket_measurable (martingale_scaledWhittRow (D n) n (hM n)) _ _ le_rfl).mono
      ((F n).le _) le_rfl
  have hDirac : WP.Probability.LawConverges μ W (Measure.dirac (σ^2*t)) id := by
    intro f
    simpa only [hEq,integral_dirac,id_eq] using hV t h f
  intro δ hδ
  have hh := WP.V5.Stage1.CriticalSplit.law_to_dirac_distance_probability μ W (σ^2*t)
    (Eventually.of_forall fun _ => inferInstance) hMeas hDirac δ hδ
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ hh
  apply Eventually.of_forall
  intro n
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  change δ ≤ dist (W n ω) (σ^2*t)
  rw [Real.dist_eq]
  exact (show δ < |W n ω-σ^2*t| from hω).le

end WP.Probability.SpineClassical
