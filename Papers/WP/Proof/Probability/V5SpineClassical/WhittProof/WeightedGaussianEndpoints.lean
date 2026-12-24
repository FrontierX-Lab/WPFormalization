import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.GaussianTerminalLimit
import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.WeightedEndpoints

/-! Joint characteristic convergence for the actual weighted endpoint values. -/

noncomputable section
namespace WP.Probability.SpineClassical
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]

/-- Probability concentration at a real constant for varying row spaces. -/
def RowConcentrates (μ : (n : ℕ) → Measure (Ω n)) (X : (n : ℕ) → Ω n → ℝ) (c : ℝ) : Prop :=
  ∀ δ > 0, Tendsto (fun n => (μ n).real {ω | δ < |X n ω-c|}) atTop (𝓝 0)

namespace RowConcentrates

lemma constant (c : ℝ) : RowConcentrates μ (fun _ _ => c) c := by
  intro δ hδ
  simpa only [sub_self,abs_zero,not_lt_of_ge hδ.le,Set.ofPred_false,measureReal_empty] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))

lemma add {X Y : (n : ℕ) → Ω n → ℝ} {a b : ℝ} (hX : RowConcentrates μ X a)
    (hY : RowConcentrates μ Y b) : RowConcentrates μ (fun n ω => X n ω+Y n ω) (a+b) := by
  intro δ hδ
  let S (n : ℕ) : Set (Ω n) := {ω | δ/2 < |X n ω-a|}
  let T (n : ℕ) : Set (Ω n) := {ω | δ/2 < |Y n ω-b|}
  have h := (hX (δ/2) (by positivity)).add (hY (δ/2) (by positivity))
  rw [add_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ h
  apply Eventually.of_forall
  intro n
  apply (measureReal_mono (s₂ := S n ∪ T n) _ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro ω hω
  by_contra h
  have hS : |X n ω-a| ≤ δ/2 := le_of_not_gt fun hs => h (Or.inl hs)
  have hT : |Y n ω-b| ≤ δ/2 := le_of_not_gt fun ht => h (Or.inr ht)
  have he : X n ω+Y n ω-(a+b) = (X n ω-a)+(Y n ω-b) := by ring
  have hbnd : |X n ω+Y n ω-(a+b)| ≤ δ := by
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add hS hT).trans_eq (by ring))
  exact (not_lt_of_ge hbnd) hω

lemma const_mul {X : (n : ℕ) → Ω n → ℝ} {a : ℝ} (hX : RowConcentrates μ X a) (b : ℝ) :
    RowConcentrates μ (fun n ω => b*X n ω) (b*a) := by
  by_cases hb : b = 0
  · subst b
    simpa only [zero_mul] using (constant (μ := μ) 0)
  intro δ hδ
  have hB := abs_pos.mpr hb
  have h := hX (δ/|b|) (div_pos hδ hB)
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ h
  apply Eventually.of_forall
  intro n
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  change δ < |b*X n ω-b*a| at hω
  rw [← mul_sub,abs_mul] at hω
  exact (div_lt_iff₀ hB).mpr (by rwa [mul_comm])

lemma sum {ι : Type*} (s : Finset ι) (X : ι → (n : ℕ) → Ω n → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ s, RowConcentrates μ (X i) (a i)) :
    RowConcentrates μ (fun n ω => ∑ i ∈ s,X i n ω) (∑ i ∈ s,a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (constant (μ := μ) 0)
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma nonneg {X : (n : ℕ) → Ω n → ℝ} {a : ℝ} (hX : RowConcentrates μ X a)
    (hX₀ : ∀ n ω, 0 ≤ X n ω) : 0 ≤ a := by
  by_contra h
  have hδ : 0 < -a/2 := by linarith
  have hh (n : ℕ) : {ω | -a/2 < |X n ω-a|} = univ := by
    ext ω
    simp only [mem_ofPred_eq,mem_univ,iff_true]
    rw [abs_of_nonneg (by linarith [hX₀ n ω])]
    linarith [hX₀ n ω]
  have ht := hX (-a/2) hδ
  simp only [hh,measureReal_def,measure_univ,ENNReal.toReal_one] at ht
  exact zero_ne_one (tendsto_nhds_unique ht tendsto_const_nhds)

end RowConcentrates

/-- The linear functional of any finite set of endpoints has the required
Gaussian characteristic function. The covariance is read from the actual
square sum at the pairwise minimum of the two endpoints. -/
theorem martingale_weighted_endpoints_characteristic_limit {ι : Type*} [Fintype ι]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : (n : ℕ) → Filtration ℕ (inferInstance : MeasurableSpace (Ω n)))
    (M : (n : ℕ) → ℕ → Ω n → ℝ) (hM : ∀ n, Martingale (M n) (F n) (μ n))
    (N : ℕ → ℕ) (h₀ : ∀ n ω, M n 0 ω = 0)
    (J : (n : ℕ) → Ω n → ℝ) (hJ : ∀ n, Integrable (J n) (μ n)) (hJ₀ : ∀ n ω, 0 ≤ J n ω)
    (hD : ∀ n i, i < N n → ∀ ω, |rowIncrement (M n) i ω| ≤ J n ω)
    (hJlim : Tendsto (fun n => ∫ ω,J n ω ∂μ n) atTop (𝓝 0))
    (K : ℕ → ι → ℕ) (hK : ∀ n j, K n j ≤ N n) (C : ι → ι → ℝ)
    (hCov : ∀ j k, RowConcentrates μ (fun n => rowOptionalBracket (M n) (min (K n j) (K n k))) (C j k))
    (a : ι → ℝ) :
    Tendsto (fun n => ∫ ω, Complex.exp (Complex.I*((∑ j,a j*M n (K n j) ω:ℝ):ℂ)) ∂μ n) atTop
      (𝓝 ((Real.exp (-(∑ j,∑k,a j*a k*C j k)/2):ℝ):ℂ)) := by
  let W (n : ℕ) := weightedRow (M n) (endpointWeights (K n) a)
  let A : ℝ := ∑ j,|a j|
  let v : ℝ := ∑ j,∑ k,a j*a k*C j k
  have ha : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  have hW (n : ℕ) : Martingale (W n) (F n) (μ n) := martingale_weightedRow (hM n) _
  have hw : ∀ n i, i < N n → ∀ ω, |rowIncrement (W n) i ω| ≤ A*J n ω := by
    intro n i hi ω
    rw [show rowIncrement (W n) i ω = (endpointWeights (K n) a i)*rowIncrement (M n) i ω from
      weightedRow_increment (M n) _ i ω,abs_mul]
    exact mul_le_mul (abs_endpointWeights_le (K n) a i) (hD n i hi ω) (abs_nonneg _) ha
  have hOpen : RowConcentrates μ (fun n => rowOptionalBracket (W n) (N n)) v := by
    have h := RowConcentrates.sum univ (fun j n ω =>
      ∑ k,a j*a k*rowOptionalBracket (M n) (min (K n j) (K n k)) ω)
      (fun j => ∑ k,a j*a k*C j k) (fun j _ =>
        RowConcentrates.sum univ (fun k n ω => a j*a k*rowOptionalBracket (M n) (min (K n j) (K n k)) ω)
          (fun k => a j*a k*C j k) (fun k _ => (hCov j k).const_mul _))
    have he : (fun n => rowOptionalBracket (W n) (N n)) =
        fun n ω => ∑ j,∑ k,a j*a k*rowOptionalBracket (M n) (min (K n j) (K n k)) ω := by
      funext n ω
      exact weightedRow_endpoints_optional_bracket (M n) (K n) a (N n) (hK n) ω
    rw [he]
    exact h
  have hv : 0 ≤ v := hOpen.nonneg (fun n ω => sum_nonneg fun _ _ => sq_nonneg _)
  have hLim : Tendsto (fun n => ∫ ω,A*J n ω ∂μ n) atTop (𝓝 0) := by
    simpa only [integral_const_mul,mul_zero] using hJlim.const_mul A
  have h := martingale_terminal_characteristic_limit μ F W hW N (fun n ω => weightedRow_zero _ _ ω)
    (fun n ω => A*J n ω) (fun n => (hJ n).const_mul A) (fun n ω => mul_nonneg ha (hJ₀ n ω))
    hw hLim v hv hOpen
  have he (n : ℕ) (ω : Ω n) : W n (N n) ω = ∑ j,a j*M n (K n j) ω :=
    weightedRow_endpoints_readout (M n) (K n) a (N n) (hK n) ω (h₀ n ω)
  simpa only [he,v] using h

end WP.Probability.SpineClassical
