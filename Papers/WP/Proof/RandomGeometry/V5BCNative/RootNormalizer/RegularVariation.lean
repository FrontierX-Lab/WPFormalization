import Papers.WP.Proof.RandomGeometry.V5BCNative.ClassicalLocalConvolution.All

/-! Own finite-shift consequences for the actual ordinary size law and the
actual finite child-Pi convolutions. These are not additional Source fields. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.RootNormalizer
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw RootEnvelope
open WP.V5.Brownian.BC.Convolution

theorem nat_sub_div_ratio (epsilon : ℕ) :
    Tendsto (fun n : ℕ => ((n-epsilon:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 (1:ℝ)) := by
  have h : Tendsto (fun n : ℕ => (1:ℝ)-(epsilon:ℝ)/(n:ℝ)) atTop (𝓝 (1:ℝ)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (epsilon:ℝ))
  apply h.congr'
  filter_upwards [eventually_ge_atTop (max epsilon 1)] with n hn
  have he : epsilon ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n≠0)
  rw [Nat.cast_sub he,sub_div,div_self hn0]

theorem power_sub_ratio (epsilon : ℕ) :
    Tendsto (fun n : ℕ => ((n-epsilon:ℕ):ℝ)^(-((3:ℝ)/2)) /
      (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 (1:ℝ)) := by
  have h := (nat_sub_div_ratio epsilon).rpow_const (p := -((3:ℝ)/2)) (Or.inl one_ne_zero)
  convert h using 1
  · funext n
    rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  · simp

theorem actual_ordinary_shift_ratio (epsilon : ℕ) (c : ℝ) (hc : 0<c)
    (hReg : Tendsto (fun n : ℕ => (ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (ordinaryLeafMass (n-epsilon)).toReal / (ordinaryLeafMass n).toReal)
      atTop (𝓝 (1:ℝ)) := by
  have hQ : Tendsto (fun n : ℕ =>
      ((ordinaryLeafMass (n-epsilon)).toReal / ((n-epsilon:ℕ):ℝ)^(-((3:ℝ)/2))) /
        ((ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2)))) atTop (𝓝 (1:ℝ)) := by
    have hd := (hReg.comp (tendsto_sub_atTop_nat epsilon)).div hReg hc.ne'
    rw [div_self hc.ne'] at hd
    exact hd.congr' (Eventually.of_forall (fun n => rfl))
  have h := hQ.mul (power_sub_ratio epsilon)
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (epsilon+1)] with n hn
  have hm : 0<n-epsilon := by omega
  have hnpos : 0<n := by omega
  have hmR : (0:ℝ) < ((n-epsilon:ℕ):ℝ) := by exact_mod_cast hm
  have hnR : (0:ℝ) < n := by exact_mod_cast hnpos
  have hpM : ((n-epsilon:ℕ):ℝ)^(-((3:ℝ)/2)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hmR _)
  have hpN : (n:ℝ)^(-((3:ℝ)/2)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hnR _)
  have hf := ENNReal.toReal_pos (ne_of_gt (NativeQ.ordinaryLeafMass_pos n hnpos))
    (ordinaryLeafMass_ne_top n)
  change (((ordinaryLeafMass (n-epsilon)).toReal / ((n-epsilon:ℕ):ℝ)^(-((3:ℝ)/2))) /
    ((ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2)))) *
    (((n-epsilon:ℕ):ℝ)^(-((3:ℝ)/2)) / (n:ℝ)^(-((3:ℝ)/2))) =
    (ordinaryLeafMass (n-epsilon)).toReal / (ordinaryLeafMass n).toReal
  field_simp [hpM,hpN,hf.ne']

theorem actual_convolution_shift_ratio [IsProbabilityMeasure ordinaryChildLaw]
    (K epsilon : ℕ) (c : ℝ) (hc : 0<c)
    (hReg : Tendsto (fun n : ℕ => (ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (convolutionMass K (n-epsilon)).toReal / (ordinaryLeafMass n).toReal)
      atTop (𝓝 (K:ℝ)) := by
  have h := ((actual_fixedK_ratio_limit c hc hReg K).comp (tendsto_sub_atTop_nat epsilon)).mul
    (actual_ordinary_shift_ratio epsilon c hc hReg)
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (epsilon+1)] with n hn
  have hm : 0<n-epsilon := by omega
  have hf := ENNReal.toReal_pos (ne_of_gt (NativeQ.ordinaryLeafMass_pos (n-epsilon) hm))
    (ordinaryLeafMass_ne_top (n-epsilon))
  have hfN := ENNReal.toReal_pos (ne_of_gt (NativeQ.ordinaryLeafMass_pos n (by omega)))
    (ordinaryLeafMass_ne_top n)
  change ((convolutionMass K (n-epsilon)).toReal / (ordinaryLeafMass (n-epsilon)).toReal) *
    ((ordinaryLeafMass (n-epsilon)).toReal / (ordinaryLeafMass n).toReal) =
    (convolutionMass K (n-epsilon)).toReal / (ordinaryLeafMass n).toReal
  field_simp [hf.ne',hfN.ne']

end WP.V5.Brownian.BC.RootNormalizer
