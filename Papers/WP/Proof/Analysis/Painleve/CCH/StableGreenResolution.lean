import Papers.WP.Proof.Analysis.Painleve.CCH.StableGreenOperator

/-! The same Green equation is uniquely soluble in ordinary bounded functions
and in the exponentially weighted space. Its weighted amplitude has a limit. -/
noncomputable section
namespace WP.Analysis.StableGreen
open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

variable {T : ℝ}

def downWeight (T : ℝ) (t : Tail T) : ℂ := (Real.exp (T - t) : ℝ)

lemma downWeight_continuous (T : ℝ) : Continuous (downWeight T) := by
  unfold downWeight
  fun_prop

lemma downWeight_norm_le (t : Tail T) : ‖downWeight T t‖ ≤ 1 := by
  rw [downWeight, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by linarith [t.property])

def descend (w : Tail T →ᵇ ℂ) : Tail T →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => downWeight T t * w t) ((downWeight_continuous T).mul w.continuous) ‖w‖ (by
      intro t
      calc
        _ ≤ 1 * ‖w‖ := by
          rw [norm_mul]
          exact mul_le_mul (downWeight_norm_le t) (w.norm_coe_le_norm t)
            (norm_nonneg _) (by norm_num)
        _ = _ := one_mul _)

lemma kernel_conjugation (t s : Tail T) :
    downWeight T t * greenKernel true t s = greenKernel false t s * downWeight T s := by
  change (Real.exp (T - t) : ℂ) * (Real.exp ((t : ℝ) - s - |(t : ℝ) - s|) : ℂ) =
    (Real.exp (-|(t : ℝ) - s|) : ℂ) * (Real.exp (T - s) : ℂ)
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

lemma descend_green (v : Tail T → ℂ) (c : ℂ)
    (w : Tail T →ᵇ ℂ)
    (hw : ∀ t, w t = c - (∫ s, greenKernel true t s * v s * w s) / 2) :
    ∀ t, descend w t = downWeight T t * c -
      (∫ s, greenKernel false t s * v s * descend w s) / 2 := by
  intro t
  change downWeight T t * w t = _
  rw [hw t, mul_sub, ← mul_div_assoc, ← integral_const_mul]
  congr 2
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  change downWeight T t * (greenKernel true t s * v s * w s) =
    greenKernel false t s * v s * (downWeight T s * w s)
  calc
    _ = (downWeight T t * greenKernel true t s) * v s * w s := by ring
    _ = _ := by rw [kernel_conjugation]; ring

lemma weighted_kernel_eventually_one (s : Tail T) :
    ∀ᶠ t : ℝ in atTop, greenKernel true (tailClip T t) s = 1 := by
  filter_upwards [eventually_ge_atTop (max T (s : ℝ))] with t ht
  have hT : T ≤ t := (le_max_left _ _).trans ht
  have hs : (s : ℝ) ≤ t := (le_max_right _ _).trans ht
  simp only [greenKernel, ite_true, tailClip, max_eq_right hT]
  rw [abs_of_nonneg (sub_nonneg.mpr hs), sub_self, Real.exp_zero, Complex.ofReal_one]

lemma weighted_green_limit (v : Tail T → ℂ) (hv : Integrable v) (c : ℂ)
    (w : Tail T →ᵇ ℂ)
    (hw : ∀ t, w t = c - (∫ s, greenKernel true t s * v s * w s) / 2) :
    Tendsto (fun t : ℝ => w (tailClip T t)) atTop
      (𝓝 (c - (∫ s, v s * w s) / 2)) := by
  have hk := greenKernel_continuous T true
  have hn := greenKernel_norm_le_one (T := T) true
  have hl : Tendsto (fun t : ℝ => ∫ s, greenKernel true (tailClip T t) s * v s * w s)
      atTop (𝓝 (∫ s, v s * w s)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun s => ‖v s‖ * ‖w‖)
      (Filter.Eventually.of_forall (fun t =>
        (kernel_integrable (greenKernel true) hk hn v hv w (tailClip T t)).aestronglyMeasurable))
      (Filter.Eventually.of_forall (fun t => Filter.Eventually.of_forall
        (kernel_bound (greenKernel true) hn v w (tailClip T t))))
      (hv.norm.mul_const ‖w‖)
    apply Filter.Eventually.of_forall
    intro s
    apply tendsto_const_nhds.congr'
    filter_upwards [weighted_kernel_eventually_one s] with t ht
    rw [ht, one_mul]
  convert tendsto_const_nhds.sub (hl.div_const 2) using 1
  funext t
  exact hw (tailClip T t)

/-- No exponential bound on the supplied ordinary bounded solution is assumed.
The weighted solution is constructed first and identified by ordinary uniqueness. -/
theorem bounded_green_has_stable_amplitude (v : Tail T → ℂ) (hv : Integrable v)
    (hsmall : (∫ s, ‖v s‖) ≤ 1) (c : ℂ) (u : Tail T →ᵇ ℂ)
    (hu : ∀ t, u t = downWeight T t * c -
      (∫ s, greenKernel false t s * v s * u s) / 2) :
    ∃ w : Tail T →ᵇ ℂ,
      u = descend w ∧
      Tendsto (fun t : ℝ => w (tailClip T t)) atTop
        (𝓝 (c - (∫ s, v s * w s) / 2)) := by
  obtain ⟨w,hw,_⟩ := exists_unique_green (greenKernel true)
    (greenKernel_continuous T true) (greenKernel_norm_le_one true) v hv hsmall
    (BoundedContinuousFunction.const (Tail T) c)
  let b : Tail T →ᵇ ℂ := descend (BoundedContinuousFunction.const (Tail T) c)
  obtain ⟨f,_hf,huniq⟩ := exists_unique_green (greenKernel false)
    (greenKernel_continuous T false) (greenKernel_norm_le_one false) v hv hsmall b
  have hu' : u = f := huniq u hu
  have hw' : descend w = f := huniq (descend w) (descend_green v c w hw)
  exact ⟨w,hu'.trans hw'.symm,weighted_green_limit v hv c w hw⟩

end WP.Analysis.StableGreen
