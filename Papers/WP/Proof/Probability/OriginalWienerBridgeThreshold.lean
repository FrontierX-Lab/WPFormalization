import Papers.WP.Proof.Probability.OriginalWienerBridgeConditioning

/-! The bridge survival formula at every endpoint, from monotonicity and
the full support of the original terminal Gaussian law. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

private abbrev W := standardWienerPathLaw.toMeasure

private theorem gaussianReal_Ioo_ne_zero (T : ℝ≥0) (hT : 0 < T) (x a b : ℝ)
    (hab : a < b) : gaussianReal x T (Ioo a b) ≠ 0 := by
  rw [gaussianReal_of_var_ne_zero _ hT.ne',withDensity_apply _ measurableSet_Ioo]
  apply ne_of_gt
  rw [setLIntegral_pos_iff (measurable_gaussianPDF _ _)]
  have hSupport : Function.support (gaussianPDF x T) = univ := by
    ext y
    simp only [Function.mem_support,mem_univ,iff_true]
    exact (gaussianPDF_pos x hT.ne' y).ne'
  rw [hSupport,univ_inter,Real.volume_Ioo,ENNReal.ofReal_pos]
  exact sub_pos.mpr hab

private theorem eq_of_mono_ae_eq_gaussian (T : ℝ≥0) (hT : 0 < T) (x : ℝ)
    {f g : ℝ → ℝ≥0∞} (hf : Monotone f) (hg : Continuous g)
    (h : ∀ᵐ y ∂gaussianReal x T, f y = g y) (y : ℝ) :
    f y = g y := by
  apply le_antisymm
  · by_contra! hlt
    have hU : IsOpen {z : ℝ | g z < f y} := isOpen_lt hg continuous_const
    obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp hU y hlt
    obtain ⟨z,hz,hZ⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (gaussianReal_Ioo_ne_zero T hT x y (y+δ) (by linarith)) (ae_restrict_of_ae h)
    have hball : z ∈ Metric.ball y δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hz.1)]
      linarith only [hz.2]
    exact (not_lt_of_ge ((hf hz.1.le).trans_eq hZ)) (hs hball)
  · by_contra! hlt
    have hU : IsOpen {z : ℝ | f y < g z} := isOpen_lt continuous_const hg
    obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp hU y hlt
    obtain ⟨z,hz,hZ⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (gaussianReal_Ioo_ne_zero T hT x (y-δ) y (by linarith)) (ae_restrict_of_ae h)
    have hball : z ∈ Metric.ball y δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hz.2)]
      linarith only [hz.1]
    exact (not_lt_of_ge (hZ.symm.trans_le (hf hz.2.le))) (hs hball)

private theorem wienerBridgeSurvivalWeight_eq (T : ℝ≥0) (x y : ℝ) (hx : 0 ≤ x) :
    wienerBridgeSurvivalWeight T x y = ENNReal.ofReal (1-Real.exp (-2*x*y/(T:ℝ))) := by
  unfold wienerBridgeSurvivalWeight
  by_cases hy : y ∈ Ici (0:ℝ)
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy, eq_comm, ENNReal.ofReal_eq_zero]
    have hy' : y < 0 := lt_of_not_ge hy
    apply sub_nonpos.mpr
    exact Real.one_le_exp_iff.mpr (div_nonneg
      (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hx) hy'.le) T.prop)

/-- The exact minimum threshold probability of the literal scalar bridge
holds at every physical terminal height. -/
theorem wienerCompactBridge_survival_above (T : ℝ≥0) (hT : 0 < T)
    (x y z : ℝ) (hzx : z ≤ x) :
    (W.map (wienerCompactBridge T)) {g | ∀ t : Iic T,
      z ≤ x+((t.val:ℝ)/(T:ℝ))*(y-x)+g t} =
        ENNReal.ofReal (1-Real.exp (-2*(x-z)*(y-z)/(T:ℝ))) := by
  let ν := W.map (wienerCompactBridge T)
  let f (y : ℝ) := ν {g | ∀ t : Iic T, z ≤ x+((t.val:ℝ)/(T:ℝ))*(y-x)+g t}
  let g (y : ℝ) := ENNReal.ofReal (1-Real.exp (-2*(x-z)*(y-z)/(T:ℝ)))
  have hf : Monotone f := by
    intro u v huv
    apply measure_mono
    intro p hp t
    have ht : 0 ≤ ((t.val:ℝ)/(T:ℝ)) := div_nonneg t.val.prop T.prop
    exact (hp t).trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_right huv x) ht)) le_rfl)
  have hg : Continuous g := ENNReal.continuous_ofReal.comp (by fun_prop)
  apply eq_of_mono_ae_eq_gaussian T hT x hf hg _ y
  filter_upwards [ae_wienerCompactBridge_survival_above T hT x z hzx] with v hv
  exact hv.trans (wienerBridgeSurvivalWeight_eq T (x-z) (v-z) (sub_nonneg.mpr hzx))

/-- The bridge at every pair of positive physical heights has positive
probability to stay nonnegative. -/
theorem wienerCompactBridge_positive_survival (T : ℝ≥0) (hT : 0 < T)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    0 < (W.map (wienerCompactBridge T)) (bridgeAboveZero T x y) := by
  unfold bridgeAboveZero
  rw [wienerCompactBridge_survival_above T hT x y 0 hx.le, sub_zero,sub_zero,
    ENNReal.ofReal_pos]
  have hTreal : 0 < (T:ℝ) := by exact_mod_cast hT
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hx) hy) hTreal))


/-- On the ordinary positive bridge at any pair of positive endpoints,
the exact threshold probability is the ratio of the two killed weights. -/
theorem wienerCompactBridge_positive_survival_above (T : ℝ≥0) (hT : 0 < T)
    (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 ≤ z) (hzx : z ≤ x) :
    let ν := W.map (wienerCompactBridge T)
    let E : Set C(Iic T,ℝ) := {g | ∀ t : Iic T, z ≤ x + ((t.val:ℝ)/(T:ℝ))*(y-x)+g t}
    IsProbabilityMeasure (ProbabilityTheory.cond ν (bridgeAboveZero T x y)) ∧
    (ProbabilityTheory.cond ν (bridgeAboveZero T x y)) E =
      (ENNReal.ofReal (1-Real.exp (-2*x*y/(T:ℝ))))⁻¹ *
      ENNReal.ofReal (1-Real.exp (-2*(x-z)*(y-z)/(T:ℝ))) := by
  intro ν E
  have hE : MeasurableSet E := by
    rw [show E = ⋂ t : Iic T, {g : C(Iic T,ℝ) | z ≤ x+((t.val:ℝ)/(T:ℝ))*(y-x)+g t} by
      ext g; simp [E]]
    exact (isClosed_iInter fun t => isClosed_le continuous_const (by fun_prop)).measurableSet
  have hSub : E ⊆ bridgeAboveZero T x y := fun _ h t => hz.trans (h t)
  have hAbove := wienerCompactBridge_survival_above T hT x y z hzx
  have hZero : ν (bridgeAboveZero T x y) = ENNReal.ofReal (1-Real.exp (-2*x*y/(T:ℝ))) := by
    simpa [ν,bridgeAboveZero] using (wienerCompactBridge_survival_above T hT x y 0 hx.le)
  have hPos := wienerCompactBridge_positive_survival T hT x y hx hy
  refine ⟨cond_isProbabilityMeasure hPos.ne', ?_⟩
  rw [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hE,
    Set.inter_eq_left.mpr hSub, hZero]
  exact congrArg (fun q => (ENNReal.ofReal (1-Real.exp (-2*x*y/(T:ℝ))))⁻¹ * q) hAbove

end WP.Probability.Wiener
