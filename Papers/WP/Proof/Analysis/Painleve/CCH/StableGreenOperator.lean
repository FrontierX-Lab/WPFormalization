import Papers.WP.Proof.Analysis.Painleve.CCH.NativeStableDifference

/-! A reusable bounded-continuous Green contraction for an integrable potential.
The kernel bound, not exponential decay of a target solution, is the input. -/
noncomputable section
namespace WP.Analysis.StableGreen
open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

abbrev Tail (T : ℝ) := {t : ℝ // T ≤ t}

def tailClip (T t : ℝ) : Tail T := ⟨max T t,le_max_left _ _⟩

def greenKernel {T : ℝ} (weighted : Bool) (t s : Tail T) : ℂ :=
  (Real.exp (if weighted then (t : ℝ) - s - |(t : ℝ) - s|
    else -|(t : ℝ) - s|) : ℝ)

lemma greenKernel_continuous (T : ℝ) (weighted : Bool) :
    Continuous (Function.uncurry (greenKernel (T := T) weighted)) := by
  cases weighted <;> simp only [greenKernel, Bool.false_eq_true, ite_false, ite_true,
    Function.uncurry_def] <;> fun_prop

lemma greenKernel_norm_le_one {T : ℝ} (weighted : Bool) (t s : Tail T) :
    ‖greenKernel weighted t s‖ ≤ 1 := by
  unfold greenKernel
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  cases weighted <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact neg_nonpos.mpr (abs_nonneg _)
  · linarith [le_abs_self ((t : ℝ) - s)]

variable {T : ℝ} (K : Tail T → Tail T → ℂ)
    (hK : Continuous (Function.uncurry K)) (hKn : ∀ t s, ‖K t s‖ ≤ 1)
    (v : Tail T → ℂ) (hv : Integrable v)

include hKn in
lemma kernel_bound (f : Tail T →ᵇ ℂ) (t s : Tail T) :
    ‖K t s * v s * f s‖ ≤ ‖v s‖ * ‖f‖ := by
  rw [norm_mul, norm_mul]
  calc
    _ ≤ 1 * ‖v s‖ * ‖f‖ := mul_le_mul
      (mul_le_mul_of_nonneg_right (hKn t s) (norm_nonneg _))
      (f.norm_coe_le_norm s) (norm_nonneg _) (by positivity)
    _ = _ := by ring

include hK hKn hv

lemma kernel_integrable (f : Tail T →ᵇ ℂ) (t : Tail T) :
    Integrable (fun s => K t s * v s * f s) := by
  have hc : Continuous (fun s => K t s) :=
    hK.comp (continuous_const.prodMk continuous_id)
  apply (hv.norm.mul_const ‖f‖).mono'
    ((hc.aestronglyMeasurable.mul hv.aestronglyMeasurable).mul
      f.continuous.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (kernel_bound K hKn v f t)

lemma kernel_integral_norm (f : Tail T →ᵇ ℂ) (t : Tail T) :
    ‖∫ s, K t s * v s * f s‖ ≤ ‖f‖ * ∫ s, ‖v s‖ := by
  calc
    _ ≤ ∫ s, ‖K t s * v s * f s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s, ‖v s‖ * ‖f‖ := integral_mono_ae
      (kernel_integrable K hK hKn v hv f t).norm (hv.norm.mul_const ‖f‖)
      (Filter.Eventually.of_forall (kernel_bound K hKn v f t))
    _ = _ := by rw [integral_mul_const, mul_comm]

lemma kernel_integral_continuous (f : Tail T →ᵇ ℂ) :
    Continuous (fun t => ∫ s, K t s * v s * f s) := by
  apply continuous_of_dominated
    (fun t => (kernel_integrable K hK hKn v hv f t).aestronglyMeasurable)
    (fun t => Filter.Eventually.of_forall (kernel_bound K hKn v f t))
    (hv.norm.mul_const ‖f‖)
  apply Filter.Eventually.of_forall
  intro s
  exact ((hK.comp (continuous_id.prodMk continuous_const)).mul continuous_const).mul
    continuous_const

def greenMap (b : Tail T →ᵇ ℂ) (f : Tail T →ᵇ ℂ) : Tail T →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => b t - (∫ s, K t s * v s * f s) / 2)
    (b.continuous.sub ((kernel_integral_continuous K hK hKn v hv f).div_const 2))
    (‖b‖ + ‖f‖ * (∫ s, ‖v s‖) / 2) (by
      intro t
      calc
        _ ≤ ‖b t‖ + ‖(∫ s, K t s * v s * f s) / 2‖ := norm_sub_le _ _
        _ ≤ ‖b‖ + ‖f‖ * (∫ s, ‖v s‖) / 2 := by
          rw [norm_div]
          norm_num only [Complex.norm_ofNat]
          exact add_le_add (b.norm_coe_le_norm t)
            (div_le_div_of_nonneg_right (kernel_integral_norm K hK hKn v hv f t)
              (by norm_num)))

lemma greenMap_difference (b f g : Tail T →ᵇ ℂ) (t : Tail T) :
    greenMap K hK hKn v hv b f t - greenMap K hK hKn v hv b g t =
      -(∫ s, K t s * v s * (f - g) s) / 2 := by
  change b t - (∫ s, K t s * v s * f s) / 2 -
    (b t - (∫ s, K t s * v s * g s) / 2) = _
  have he : (fun s => K t s * v s * (f - g) s) =
      (fun s => K t s * v s * f s - K t s * v s * g s) := by
    funext s
    simp only [BoundedContinuousFunction.sub_apply]
    ring
  rw [he, integral_sub (kernel_integrable K hK hKn v hv f t)
    (kernel_integrable K hK hKn v hv g t)]
  ring

lemma greenMap_contracting (hsmall : (∫ s, ‖v s‖) ≤ 1) (b : Tail T →ᵇ ℂ) :
    ContractingWith (1 / 2) (greenMap K hK hKn v hv b) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro f g
  rw [dist_eq_norm, dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  rw [BoundedContinuousFunction.sub_apply, greenMap_difference]
  simp only [norm_div, norm_neg, Complex.norm_ofNat]
  calc
    _ ≤ ‖f - g‖ * (∫ s, ‖v s‖) / 2 :=
      div_le_div_of_nonneg_right (kernel_integral_norm K hK hKn v hv (f - g) t)
        (by norm_num)
    _ ≤ ‖f - g‖ * 1 / 2 := by gcongr
    _ = _ := by norm_num; ring

/-- Existence and uniqueness in the ordinary bounded continuous space. -/
theorem exists_unique_green (hsmall : (∫ s, ‖v s‖) ≤ 1) (b : Tail T →ᵇ ℂ) :
    ∃ f : Tail T →ᵇ ℂ,
      (∀ t, f t = b t - (∫ s, K t s * v s * f s) / 2) ∧
      ∀ g : Tail T →ᵇ ℂ,
        (∀ t, g t = b t - (∫ s, K t s * v s * g s) / 2) → g = f := by
  let G := greenMap K hK hKn v hv b
  have hG := greenMap_contracting K hK hKn v hv hsmall b
  let f := hG.fixedPoint
  have hf : G f = f := hG.fixedPoint_isFixedPt
  refine ⟨f,?_,?_⟩
  · intro t
    exact (congrArg (fun k : Tail T →ᵇ ℂ => k t) hf).symm
  · intro g hg
    apply hG.fixedPoint_unique
    apply BoundedContinuousFunction.ext
    intro t
    exact (hg t).symm

end WP.Analysis.StableGreen
