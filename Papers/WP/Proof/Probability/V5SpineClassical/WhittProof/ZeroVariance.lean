import Papers.WP.Proof.Probability.V5SpineClassical.WhittProof.ZeroBracketRows

/-! The zero-variance case of the original Whitt discrete theorem. -/

noncomputable section
namespace WP.Probability.SpineClassical
open Set Finset Filter MeasureTheory ProbabilityTheory SpineClassicalProposal
open scoped Topology ENNReal

private def zeroCadlagPath : Path := ⟨fun _ => 0, IsCadlag.const⟩

private theorem bounded_continuous_path_test_near_zero (hJ : J1ClassicalFacts)
    (f : BoundedContinuousFunction Path ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : Path, (∀ t, |y.val t| < δ) → |f y-f zeroCadlagPath| < ε := by
  by_contra h
  push Not at h
  have hEach (n : ℕ) : ∃ y : Path, (∀ t, |y.val t| < 1/((n:ℝ)+1)) ∧
      ε ≤ |f y-f zeroCadlagPath| := h _ (by positivity)
  choose y hNear hFar using hEach
  let τ (_ : ℕ) := OrderIso.refl Time
  have hClock : Tendsto (fun n => clockError (τ n)) atTop (𝓝 0) := by
    simpa only [τ,clockError,OrderIso.refl_apply,edist_self,iSup_const] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ≥0∞)) atTop (𝓝 0))
  have hCap : Tendsto (fun n : ℕ => ENNReal.ofReal (1/((n:ℝ)+1))) atTop (𝓝 0) := by
    have hh := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
    have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hh
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,ENNReal.ofReal_zero] using ht
  have hMatch : Tendsto (fun n => matchingError (y n) zeroCadlagPath (τ n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCap
      (Eventually.of_forall fun _ => bot_le)
    apply Eventually.of_forall
    intro n
    unfold matchingError
    apply iSup_le
    intro t
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    simpa only [τ,OrderIso.refl_apply,zeroCadlagPath,Real.dist_eq,sub_zero] using (hNear n t).le
  have hy := (hJ.2.2 y zeroCadlagPath).mpr ⟨τ,hClock,hMatch⟩
  have hf : Tendsto (fun n => f (y n)) atTop (𝓝 (f zeroCadlagPath)) := f.continuous.continuousAt.tendsto.comp hy
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hf ε hε
  have hNearF := hN N le_rfl
  rw [Real.dist_eq] at hNearF
  exact (not_lt_of_ge (hFar N)) hNearF

/-- The exact degenerate-variance specialization with the same arrays, path
and laws as `WhittDiscreteTarget`. Only the original terminal bracket
and maximum-jump hypotheses at time one are needed in this case. -/
theorem whitt_discrete_zero_variance (hJ : J1ClassicalFacts)
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : (n : ℕ) → Filtration ℕ (inferInstance : MeasurableSpace (Ω n)))
    (D : (n : ℕ) → ℕ → Ω n → ℝ)
    (hM : ∀ n, Martingale (fun k ω => ∑ i ∈ range k,D n i ω) (F n) (μ n))
    (X : (n : ℕ) → Ω n → Path) (hX : ∀ n, AEMeasurable (X n) (μ n))
    (hRead : ∀ n ω t, (X n ω).val t = scaledSum (D n) n t.val ω)
    (hJint : ∀ n, Integrable (scaledMaxJump (D n) n 1) (μ n))
    (hJlim : Tendsto (fun n => ∫ ω,scaledMaxJump (D n) n 1 ω ∂μ n) atTop (𝓝 0))
    (hV : WP.Probability.LawConverges μ (fun n => scaledBracket (D n) n 1)
      (Measure.dirac ()) (fun _ : Unit => (0:ℝ)))
    {ΩB : Type} [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
    (Z : ΩB → Path) (hZ : ∀ᵐ ω ∂νB, ∀ t, (Z ω).val t = 0) :
    WP.Probability.LawConverges μ X νB Z := by
  letI : BorelSpace Path := hJ.1
  intro f
  have hZ' : ∀ᵐ ω ∂νB, f (Z ω) = f zeroCadlagPath := hZ.mono fun ω h => by
    congr 1
    have he : (Z ω).val = zeroCadlagPath.val := funext h
    cases hX : Z ω
    cases hzero : zeroCadlagPath
    rw [hX,hzero] at he
    cases he
    rfl
  rw [integral_congr_ae hZ']
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ,hδ,hNear⟩ := bounded_continuous_path_test_near_zero hJ f (ε/2) (by linarith)
  let M (n k : ℕ) (ω : Ω n) := (∑ i ∈ range k,D n i ω)/Real.sqrt ((n+1:ℕ):ℝ)
  let A (n : ℕ) : Set (Ω n) := {ω | ∃ k ≤ n+1, δ ≤ |M n k ω|}
  have hProb := whitt_discrete_zero_variance_maximum μ F D hM hJint hJlim hV δ hδ
  change Tendsto (fun n => (μ n).real (A n)) atTop (𝓝 0) at hProb
  let C := 2*‖f‖
  have hCost : Tendsto (fun n => C*(μ n).real (A n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hProb.const_mul C
  apply eventually_atTop.mp
  filter_upwards [hCost.eventually (eventually_lt_nhds (show 0 < ε/2 by linarith))] with n hCostn
  have hA : MeasurableSet (A n) := by
    have he : A n = ⋃ k : Fin (n+2), {ω | δ ≤ |M n k ω|} := by
      ext ω
      simp only [A,mem_ofPred_eq,mem_iUnion]
      exact ⟨fun ⟨k,hk,h⟩ => ⟨⟨k,by omega⟩,h⟩,fun ⟨k,h⟩ => ⟨k,by have := k.isLt; omega,h⟩⟩
    rw [he]
    apply MeasurableSet.iUnion
    intro k
    exact measurableSet_le measurable_const ((((hM n).stronglyMeasurable k.val).mono
      ((F n).le k.val)).measurable.div_const _).abs
  have hF : Integrable (fun ω => f (X n ω)) (μ n) :=
    Integrable.of_bound (f.continuous.measurable.comp_aemeasurable (hX n)).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun ω => f.norm_coe_le_norm (X n ω))
  have hDom (ω : Ω n) : |f (X n ω)-f zeroCadlagPath| ≤ ε/2+(A n).indicator (fun _ => C) ω := by
    by_cases h : ω ∈ A n
    · rw [indicator_of_mem h]
      have hx := f.norm_coe_le_norm (X n ω)
      have hzero := f.norm_coe_le_norm zeroCadlagPath
      rw [Real.norm_eq_abs] at hx hzero
      exact (abs_sub _ _).trans (by dsimp [C];linarith)
    · rw [indicator_of_notMem h,add_zero]
      apply (hNear (X n ω) _).le
      intro t
      rw [hRead]
      let k := ⌊(((n+1:ℕ):ℝ))*t.val⌋₊
      have hk : k ≤ n+1 := by
        have ht := Nat.floor_le_floor (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ (n+1:ℕ)) t.property.2)
        simpa only [k,Nat.floor_natCast] using ht
      exact lt_of_not_ge (fun ht => h ⟨k,hk,ht⟩)
  have hDiff := hF.sub (integrable_const (f zeroCadlagPath))
  have hDomInt : Integrable (fun ω => ε/2+(A n).indicator (fun _ => C) ω) (μ n) :=
    (integrable_const (ε/2)).add ((integrable_const C).indicator hA)
  have hBound := (abs_integral_le_integral_abs (f := fun ω => f (X n ω)-f zeroCadlagPath)).trans
    (integral_mono hDiff.abs hDomInt hDom)
  rw [integral_sub hF (integrable_const _),integral_add (integrable_const (ε/2))
    ((integrable_const C).indicator hA),integral_indicator hA,setIntegral_const] at hBound
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul] at hBound
  rw [Real.dist_eq]
  change C * ((μ n) (A n)).toReal < ε/2 at hCostn
  exact hBound.trans_lt (by rw [mul_comm ((μ n) (A n)).toReal C]; linarith only [hCostn])

end WP.Probability.SpineClassical
