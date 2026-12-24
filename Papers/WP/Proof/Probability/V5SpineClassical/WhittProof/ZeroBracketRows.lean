import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.OptionalBracketTail
import Papers.WP.Proof.Probability.V5SpineClassicalProposal.WhittTarget
import Papers.WP.Proof.Spectral.CriticalMatching.CriticalSplit.ConstantProbability

/-! Rows with vanishing optional bracket have a uniformly vanishing maximum. -/

noncomputable section
namespace WP.Probability.SpineClassical
open MeasureTheory ProbabilityTheory Set Filter Finset SpineClassicalProposal
open scoped Topology

private theorem martingale_row_maximum_tendsto_zero {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : (n : ℕ) → Filtration ℕ (inferInstance : MeasurableSpace (Ω n)))
    (M : (n : ℕ) → ℕ → Ω n → ℝ) (hM : ∀ n, Martingale (M n) (F n) (μ n))
    (N : ℕ → ℕ) (h₀ : ∀ n ω, M n 0 ω = 0)
    (J : (n : ℕ) → Ω n → ℝ) (hJ : ∀ n, Integrable (J n) (μ n))
    (hJ₀ : ∀ n ω, 0 ≤ J n ω) (hDom : ∀ n i, i < N n → ∀ ω, |M n (i+1) ω-M n i ω| ≤ J n ω)
    (hJlim : Tendsto (fun n => ∫ ω,J n ω ∂μ n) atTop (𝓝 0))
    (hV : ∀ b > 0, Tendsto (fun n => (μ n).real
      {ω | b < ∑ i ∈ range (N n),(M n (i+1) ω-M n i ω)^2}) atTop (𝓝 0))
    (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n => (μ n).real {ω | ∃ k ≤ N n, a ≤ |M n k ω|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let c := min a 1*a-(min a 1)^2/2
  have hc : 0 < c := stoppedEnergy_crossing_threshold_pos a ha
  let b := c*ε/2
  have hb : 0 < b := by dsimp [b]; positivity
  have hJev := hJlim.eventually (eventually_lt_nhds (show 0 < c*ε/8 by positivity))
  have hVev := (hV b hb).eventually (eventually_lt_nhds (show 0 < ε/4 by positivity))
  apply eventually_atTop.mp
  filter_upwards [hJev,hVev] with n hJn hVn
  let A : Set (Ω n) := {ω | ∃ k ≤ N n, a ≤ |M n k ω|}
  let G : Set (Ω n) := {ω | (∑ i ∈ range (N n),(M n (i+1) ω-M n i ω)^2) ≤ b ∧ ω ∈ A}
  let B : Set (Ω n) := {ω | b < ∑ i ∈ range (N n),(M n (i+1) ω-M n i ω)^2}
  have hSub : A ⊆ G ∪ B := by
    intro ω hω
    by_cases h : (∑ i ∈ range (N n),(M n (i+1) ω-M n i ω)^2) ≤ b
    · exact Or.inl ⟨h,hω⟩
    · exact Or.inr (lt_of_not_ge h)
  have hA : (μ n).real A ≤ (μ n).real G+(μ n).real B := by
    unfold Measure.real
    rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩)
      ((measure_mono hSub).trans (measure_union_le G B))
  have hG := martingale_maximal_tail_of_optional_bracket (hM n) (N n) (h₀ n)
    a b ha hb.le (J n) (hJ n) (hJ₀ n) (hDom n)
  change c*(μ n).real G ≤ b/2+2*(∫ ω,J n ω ∂μ n) at hG
  have hG' : (μ n).real G < ε/2 := by
    have hh : (μ n).real G*c < ε/2*c := by
      dsimp only [b] at hG
      nlinarith only [hG,hJn]
    exact (lt_of_mul_lt_mul_right hh hc.le)
  change (μ n).real B < ε/4 at hVn
  change dist ((μ n).real A) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  linarith only [hA,hG',hVn,hε]

/-- The exact floor-indexed Whitt paths have vanishing positional maxima when
    their terminal optional bracket converges to zero and maximal jumps vanish in L¹. -/
theorem whitt_discrete_zero_variance_maximum {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : (n : ℕ) → Filtration ℕ (inferInstance : MeasurableSpace (Ω n)))
    (D : (n : ℕ) → ℕ → Ω n → ℝ)
    (hM : ∀ n, Martingale (fun k ω => ∑ i ∈ range k,D n i ω) (F n) (μ n))
    (hJ : ∀ n, Integrable (scaledMaxJump (D n) n 1) (μ n))
    (hJlim : Tendsto (fun n => ∫ ω,scaledMaxJump (D n) n 1 ω ∂μ n) atTop (𝓝 0))
    (hV : WP.Probability.LawConverges μ (fun n => scaledBracket (D n) n 1)
      (Measure.dirac ()) (fun _ : Unit => (0:ℝ))) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun n => (μ n).real {ω | ∃ k ≤ n+1,
      a ≤ |(∑ i ∈ range k,D n i ω)/Real.sqrt ((n+1:ℕ):ℝ)|}) atTop (𝓝 0) := by
  let M (n k : ℕ) (ω : Ω n) := (∑ i ∈ range k,D n i ω)/Real.sqrt ((n+1:ℕ):ℝ)
  have hMR (n : ℕ) : Martingale (M n) (F n) (μ n) := by
    have he : M n = (Real.sqrt ((n+1:ℕ):ℝ))⁻¹ • (fun k ω => ∑ i ∈ range k,D n i ω) := by
      funext k ω
      simp only [M,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
    rw [he]
    exact (hM n).smul ((Real.sqrt ((n+1:ℕ):ℝ))⁻¹)
  have hi (n i : ℕ) (ω : Ω n) : M n (i+1) ω-M n i ω = D n i ω/Real.sqrt ((n+1:ℕ):ℝ) := by
    unfold M
    rw [sum_range_succ,add_div,add_sub_cancel_left]
  have hN (n : ℕ) : ⌊(((n+1:ℕ):ℝ))*1⌋₊ = n+1 := by rw [mul_one,Nat.floor_natCast]
  have hS (n : ℕ) : 0 < Real.sqrt ((n+1:ℕ):ℝ) := by positivity
  let J (n : ℕ) (ω : Ω n) := scaledMaxJump (D n) n 1 ω
  have hBounded (n : ℕ) (ω : Ω n) : BddAbove (insert 0 ((fun i : ℕ => |D n i ω|) ''
      (↑(range (n+1)) : Set ℕ))) := (Set.Finite.insert _ ((range (n+1)).finite_toSet.image _)).bddAbove
  have hJ₀ (n : ℕ) (ω : Ω n) : 0 ≤ J n ω := by
    unfold J scaledMaxJump
    rw [hN]
    exact div_nonneg (le_csSup (hBounded n ω) (mem_insert _ _)) (hS n).le
  have hJD (n i : ℕ) (h : i < n+1) (ω : Ω n) : |M n (i+1) ω-M n i ω| ≤ J n ω := by
    unfold J scaledMaxJump
    rw [hN,hi,abs_div,abs_of_pos (hS n)]
    apply div_le_div_of_nonneg_right _ (hS n).le
    exact le_csSup (hBounded n ω) (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (mem_range.mpr h)))
  have hVeq (n : ℕ) (ω : Ω n) : (∑ i ∈ range (n+1),(M n (i+1) ω-M n i ω)^2) =
      scaledBracket (D n) n 1 ω := by
    simp only [scaledBracket,hN,hi,div_pow,Real.sq_sqrt (Nat.cast_nonneg (n+1)),sum_div]
  have hMeas (n : ℕ) : Measurable (scaledBracket (D n) n 1) := by
    have he : scaledBracket (D n) n 1 = fun ω => ∑ i ∈ range (n+1),(M n (i+1) ω-M n i ω)^2 := by
      funext ω
      exact (hVeq n ω).symm
    rw [he]
    apply Finset.measurable_sum
    intro i _
    exact ((((hMR n).stronglyMeasurable (i+1)).mono ((F n).le _)).measurable.sub
      (((hMR n).stronglyMeasurable i).mono ((F n).le _)).measurable).pow_const _
  have hDirac : WP.Probability.LawConverges μ (fun n => scaledBracket (D n) n 1)
      (Measure.dirac (0:ℝ)) id := by
    intro f
    simpa only [integral_dirac, id_eq] using hV f
  have hTail (b : ℝ) (hb : 0 < b) : Tendsto (fun n => (μ n).real
      {ω | b < ∑ i ∈ range (n+1),(M n (i+1) ω-M n i ω)^2}) atTop (𝓝 0) := by
    have h := WP.V5.Stage1.CriticalSplit.law_to_dirac_distance_probability μ
      (fun n => scaledBracket (D n) n 1) 0 (Eventually.of_forall fun n => inferInstance)
      hMeas hDirac b hb
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ h
    apply Eventually.of_forall
    intro n
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    change b < _ at hω
    rw [hVeq] at hω
    change b ≤ dist (scaledBracket (D n) n 1 ω) 0
    rw [Real.dist_eq,sub_zero]
    exact hω.le.trans (le_abs_self _)
  exact martingale_row_maximum_tendsto_zero μ F M hMR (fun n => n+1) (fun n ω => by simp [M])
    J hJ hJ₀ hJD hJlim hTail a ha

end WP.Probability.SpineClassical
