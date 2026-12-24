import Papers.WP.Proof.Analysis.Painleve.CCH.StableGreenResolution

/-! Zero-amplitude uniqueness uses the same proved Green contraction. No
infinite Green representation is newly assumed for the actual native solution. -/
noncomputable section
namespace WP.Analysis.StableGreen
open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

variable {T : ℝ}

lemma weighted_green_norm (v : Tail T → ℂ) (hv : Integrable v) (c : ℂ)
    (w : Tail T →ᵇ ℂ)
    (hw : ∀ t, w t = c - (∫ s, greenKernel true t s * v s * w s) / 2) :
    ‖w‖ ≤ ‖c‖ + ‖w‖ * (∫ s, ‖v s‖) / 2 := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  rw [hw t]
  calc
    _ ≤ ‖c‖ + ‖(∫ s, greenKernel true t s * v s * w s) / 2‖ := norm_sub_le _ _
    _ ≤ ‖c‖ + ‖w‖ * (∫ s, ‖v s‖) / 2 := by
      rw [norm_div,Complex.norm_ofNat]
      exact add_le_add (le_refl ‖c‖) (div_le_div_of_nonneg_right
        (kernel_integral_norm (greenKernel true) (greenKernel_continuous T true)
          (greenKernel_norm_le_one true) v hv w t) (by norm_num : 0 ≤ (2 : ℝ)))

lemma weighted_green_zero (v : Tail T → ℂ) (hv : Integrable v)
    (hsmall : (∫ s, ‖v s‖) ≤ 1 / 2) (c : ℂ) (w : Tail T →ᵇ ℂ)
    (hw : ∀ t, w t = c - (∫ s, greenKernel true t s * v s * w s) / 2)
    (hzero : c - (∫ s, v s * w s) / 2 = 0) : w = 0 := by
  have hc : ‖c‖ ≤ ‖w‖ * (∫ s, ‖v s‖) / 2 := by
    have he : c = (∫ s, v s * w s) / 2 := sub_eq_zero.mp hzero
    rw [he,norm_div,Complex.norm_ofNat]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hbound := kernel_integral_norm (fun _ _ : Tail T => (1 : ℂ))
      (by fun_prop) (by intro _ _; norm_num) v hv w (⟨T,le_rfl⟩ : Tail T)
    simpa only [one_mul] using hbound
  have hwbound := weighted_green_norm v hv c w hw
  have hprod := mul_le_mul_of_nonneg_left hsmall (norm_nonneg w)
  have hnorm : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
  exact norm_eq_zero.mp hnorm

/-- The actual amplitude-zero input is used only after the weighted solution
has been constructed and identified by ordinary bounded uniqueness. -/
theorem bounded_green_zero_amplitude (v : Tail T → ℂ) (hv : Integrable v)
    (hsmall : (∫ s, ‖v s‖) ≤ 1 / 2) (c : ℂ) (u : Tail T →ᵇ ℂ)
    (hu : ∀ t, u t = downWeight T t * c -
      (∫ s, greenKernel false t s * v s * u s) / 2)
    (hzero : Tendsto (fun t : ℝ => Complex.exp (t : ℂ) * u (tailClip T t))
      atTop (𝓝 0)) : u = 0 := by
  have hsmall1 : (∫ s, ‖v s‖) ≤ 1 := hsmall.trans (by norm_num)
  obtain ⟨w,hw,_⟩ := exists_unique_green (greenKernel true)
    (greenKernel_continuous T true) (greenKernel_norm_le_one true) v hv hsmall1
    (BoundedContinuousFunction.const (Tail T) c)
  let b := descend (BoundedContinuousFunction.const (Tail T) c)
  obtain ⟨f,_hf,huniq⟩ := exists_unique_green (greenKernel false)
    (greenKernel_continuous T false) (greenKernel_norm_le_one false) v hv hsmall1 b
  have he : u = descend w := (huniq u hu).trans
    (huniq (descend w) (descend_green v c w hw)).symm
  have hl := weighted_green_limit v hv c w hw
  have hl' : Tendsto (fun t : ℝ => Complex.exp (t : ℂ) * u (tailClip T t)) atTop
      (𝓝 (Complex.exp (T : ℂ) * (c - (∫ s, v s * w s) / 2))) := by
    apply (tendsto_const_nhds.mul hl).congr'
    filter_upwards [eventually_ge_atTop T] with t ht
    have hc : tailClip T t = (⟨t,ht⟩ : Tail T) := Subtype.ext (max_eq_right ht)
    rw [he,hc]
    change Complex.exp (T : ℂ) * w ⟨t,ht⟩ =
      Complex.exp (t : ℂ) * ((Real.exp (T - t) : ℂ) * w ⟨t,ht⟩)
    have hexp : Complex.exp (t : ℂ) * (Real.exp (T - t) : ℂ) = Complex.exp (T : ℂ) := by
      rw [Complex.ofReal_exp,← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← mul_assoc,hexp]
  have hL := tendsto_nhds_unique hl' hzero
  have hw0 := weighted_green_zero v hv hsmall c w hw
    ((mul_eq_zero.mp hL).resolve_left (Complex.exp_ne_zero _))
  rw [he,hw0]
  apply BoundedContinuousFunction.ext
  intro t
  change downWeight T t * 0 = 0
  exact mul_zero _

end WP.Analysis.StableGreen
