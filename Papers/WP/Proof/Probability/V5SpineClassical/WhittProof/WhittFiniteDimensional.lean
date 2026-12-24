import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.WhittRowData
import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.BrownianEndpointLaw
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! The original Whitt paths converge at every finite set of endpoint times. -/

noncomputable section
namespace WP.Probability.SpineClassical
open MeasureTheory ProbabilityTheory Finset Set Filter SpineClassicalProposal WithLp
open BoundedContinuousFunction
open scoped Topology RealInnerProductSpace NNReal

local notation "Path" => SpineClassicalProposal.Path

lemma measurable_path_eval (t : Time) : Measurable (fun x : Path => x.val t) :=
  (measurable_pi_apply t).comp (show Measurable Path.val from Measurable.of_comap_le le_rfl)

lemma measurable_path_finite_eval {ι : Type*} [Fintype ι] (t : ι → Time) :
    Measurable (fun x : Path => (toLp 2 (fun j => x.val (t j)) : EuclideanSpace ℝ ι)) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.continuous.measurable.comp
  exact Measurable.of_eval fun j => measurable_path_eval (t j)

theorem whitt_discrete_finite_dimensional {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : (n : ℕ) → Filtration ℕ (inferInstance : MeasurableSpace (Ω n)))
    (D : (n : ℕ) → ℕ → Ω n → ℝ)
    (hM : ∀ n, Martingale (fun k ω => ∑ i ∈ range k,D n i ω) (F n) (μ n))
    (X : (n : ℕ) → Ω n → Path) (hX : ∀ n, AEMeasurable (X n) (μ n))
    (hRead : ∀ n ω t, (X n ω).val t = scaledSum (D n) n t.val ω)
    (σ : ℝ) (hJint : ∀ n, Integrable (scaledMaxJump (D n) n 1) (μ n))
    (hJlim : Tendsto (fun n => ∫ ω,scaledMaxJump (D n) n 1 ω ∂μ n) atTop (𝓝 0))
    (hV : ∀ t : ℝ, 0 < t → WP.Probability.LawConverges μ (fun n => scaledBracket (D n) n t)
      (Measure.dirac ()) (fun _ : Unit => σ^2*t))
    {ΩB : Type} [MeasurableSpace ΩB] (ν : Measure ΩB) [IsProbabilityMeasure ν]
    (B : ℝ≥0 → ΩB → ℝ) (hB : IsBrownianReal B ν)
    (Z : ΩB → Path) (hZ : AEMeasurable Z ν)
    (hZRead : ∀ᵐ ω ∂ν, ∀ t : Time, (Z ω).val t = σ*B (brownianTime t) ω)
    {ι : Type*} [Fintype ι] (t : ι → Time) :
    TendstoInDistribution (fun n ω => (toLp 2 (fun j => (X n ω).val (t j)) : EuclideanSpace ℝ ι))
      atTop (fun ω => (toLp 2 (fun j => (Z ω).val (t j)) : EuclideanSpace ℝ ι)) μ ν := by
  let M (n : ℕ) := scaledWhittRow (D n) n
  let K (n : ℕ) (j : ι) := scaledWhittIndex n (t j).val
  let C (j k : ι) : ℝ := σ^2*min (t j).val (t k).val
  have hK (n : ℕ) (j : ι) : K n j ≤ n+1 := by
    rw [← scaledWhittIndex_one n]
    exact scaledWhittIndex_mono n (t j).property.2
  have hC (j k : ι) : RowConcentrates μ (fun n => rowOptionalBracket (M n) (min (K n j) (K n k))) (C j k) := by
    simpa only [M,K,C,scaledWhittIndex_min] using
      whitt_optional_bracket_concentrates μ F D hM σ (min (t j).val (t k).val)
        (le_min (t j).property.1 (t k).property.1) hV
  let ex (n : ℕ) (ω : Ω n) : EuclideanSpace ℝ ι := toLp 2 (fun j => (X n ω).val (t j))
  let ez (ω : ΩB) : EuclideanSpace ℝ ι := toLp 2 (fun j => (Z ω).val (t j))
  let eb (ω : ΩB) : EuclideanSpace ℝ ι := toLp 2 (fun j => σ*B (brownianTime (t j)) ω)
  have hEx (n : ℕ) : AEMeasurable (ex n) (μ n) := (measurable_path_finite_eval t).comp_aemeasurable (hX n)
  have hEz : AEMeasurable ez ν := (measurable_path_finite_eval t).comp_aemeasurable hZ
  have hMap : ν.map ez = ν.map eb := by
    apply Measure.map_congr
    filter_upwards [hZRead] with ω hω
    apply PiLp.ext
    intro j
    exact hω (t j)
  apply TendstoInDistribution.of_tendsto_charFun hEx hEz
  intro a
  have hLim := martingale_weighted_endpoints_characteristic_limit μ F M
    (fun n => martingale_scaledWhittRow (D n) n (hM n)) (fun n => n+1)
    (fun n ω => scaledWhittRow_zero (D n) n ω) (fun n => scaledMaxJump (D n) n 1)
    hJint (fun n ω => (scaledWhittRow_max_jump (D n) n ω).1)
    (fun n i hi ω => (scaledWhittRow_max_jump (D n) n ω).2 i hi)
    hJlim K hK C hC (fun j => a j)
  have hChar (n : ℕ) : charFun ((μ n).map (ex n)) a =
      ∫ ω, Complex.exp (Complex.I*((∑ j,a j*M n (K n j) ω:ℝ):ℂ)) ∂μ n := by
    rw [charFun_eq_integral_innerProbChar,integral_map (hEx n) (innerProbChar a).continuous.aestronglyMeasurable]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by
      change innerProbChar a (ex n ω) = _
      rw [innerProbChar_apply,EuclideanSpace.inner_eq_star_dotProduct]
      congr 1
      simp only [dotProduct,star_trivial,ex,ofLp_toLp,hRead,← scaledWhittRow_at_time]
      rw [mul_comm]
  rw [hMap,brownian_endpoints_charFun B hB t σ a]
  simpa only [hChar,C] using hLim

end WP.Probability.SpineClassical
