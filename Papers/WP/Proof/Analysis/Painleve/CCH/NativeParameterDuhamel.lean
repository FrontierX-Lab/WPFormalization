import Papers.WP.Proof.Analysis.Painleve.CCH.NativeParameterLift

/-! Actual finite Duhamel identities for every original NativeSmall. Infinite-tail
control, and hence the original parameter limit, are not asserted here. -/
noncomputable section
namespace WP.Analysis.PainleveNativeParameter
open Set Filter MeasureTheory
open scoped Topology
open WP.External.PainleveAnalytic

def normalEigen (i : Fin 2) : ℂ := if i = 0 then 1 else -1

def normalDefect (q : ℂ) (y : Fin 2 → ℂ) : Fin 2 → ℂ :=
  piNormalF0 q + piNormalG q y

lemma piNormalRHS_component (q : ℂ) (y : Fin 2 → ℂ) (i : Fin 2) :
    piNormalRHS q y i = -normalEigen i * y i - (q / 2) * y i + normalDefect q y i := by
  fin_cases i <;> simp [piNormalRHS, normalDefect, normalEigen, Matrix.vecHead, Matrix.vecTail,
    Pi.smul_apply, smul_eq_mul] <;> ring

/-- The two literal diagonal integrating factors, on the principal square-root branch. -/
def normalAmplitude (h : ℂ → ℂ) (i : Fin 2) (z : ℂ) : ℂ :=
  Complex.sqrt z * Complex.exp (normalEigen i * z) * nativeNormalLift h z i

def normalAmplitudeKernel (h : ℂ → ℂ) (i : Fin 2) (z : ℂ) : ℂ :=
  Complex.sqrt z * Complex.exp (normalEigen i * z) *
    normalDefect z⁻¹ (nativeNormalLift h z) i

lemma principalSqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z :=
  Complex.cpow_nat_inv_pow z (by norm_num : (2 : ℕ) ≠ 0)

lemma principalSqrt_hasDerivAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt Complex.sqrt ((Complex.sqrt z)⁻¹ / 2) z := by
  convert Complex.hasDerivAt_sqrt hz using 1
  rw [Complex.sqrt, show (-1 / 2 : ℂ) = -(2⁻¹) by norm_num, Complex.cpow_neg]

lemma principalSqrt_inv {z : ℂ} (hz : z ≠ 0) :
    (Complex.sqrt z)⁻¹ = Complex.sqrt z / z := by
  have hs : Complex.sqrt z ≠ 0 := by
    intro he
    have hsq := principalSqrt_sq z
    rw [he, zero_pow (by norm_num)] at hsq
    exact hz hsq.symm
  field_simp [hs, hz]
  exact (principalSqrt_sq z).symm

lemma normalAmplitude_analyticAt (h : ℂ → ℂ) (i : Fin 2) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) (ha : AnalyticAt ℂ (nativeNormalLift h) z) :
    AnalyticAt ℂ (normalAmplitude h i) z := by
  have hs : AnalyticAt ℂ Complex.sqrt z :=
    Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane z hz
  have hi := (analyticAt_pi_iff.mp ha) i
  exact (hs.mul ((analyticAt_const.mul analyticAt_id).cexp)).mul hi

/-- The diagonal ODE cancels the derivative of its actual integrating factor. -/
theorem normalAmplitude_hasDerivAt (h : ℂ → ℂ) (i : Fin 2) {z : ℂ}
    (hz : z ∈ Complex.slitPlane)
    (hn : HasDerivAt (nativeNormalLift h)
      (piNormalRHS z⁻¹ (nativeNormalLift h z)) z) :
    HasDerivAt (normalAmplitude h i) (normalAmplitudeKernel h i z) z := by
  have hc := (hasDerivAt_pi.mp hn) i
  have hd := ((principalSqrt_hasDerivAt hz).mul
    (((hasDerivAt_id z).const_mul (normalEigen i)).cexp)).mul hc
  convert hd using 1
  · funext w
    rfl
  · dsimp only [normalAmplitudeKernel, Pi.mul_apply, id_eq]
    rw [principalSqrt_inv (Complex.slitPlane_ne_zero hz), piNormalRHS_component]
    ring

/-- All derivative and branch premises are produced by the original NativeSmall. -/
theorem nativeSmall_selected_amplitudes (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ∃ R : ℝ, 1 < R ∧ ∀ t : ℝ, R < t → ∀ i : Fin 2,
      AnalyticAt ℂ (normalAmplitude h i) (ray (selectedAngle s) t) ∧
      HasDerivAt (normalAmplitude h i)
        (normalAmplitudeKernel h i (ray (selectedAngle s) t)) (ray (selectedAngle s) t) := by
  obtain ⟨R, hR, hd⟩ := nativeSmall_selected_normal_form s h hn
  refine ⟨R, hR, ?_⟩
  intro t ht i
  obtain ⟨ha, _, he⟩ := hd t ht
  have ht0 : 0 < t := lt_trans (by norm_num : (0 : ℝ) < 1) (hR.trans ht)
  have hz := selectedRay_mem_slitPlane s ht0
  exact ⟨normalAmplitude_analyticAt h i hz ha, normalAmplitude_hasDerivAt h i hz he⟩

/-- Genuine finite Volterra identity. No convergence or integrability at infinity is assumed. -/
theorem nativeSmall_selected_duhamel (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ∃ R : ℝ, 1 < R ∧ ∀ a b : ℝ, R < a → a ≤ b → ∀ i : Fin 2,
      IntervalIntegrable (fun t : ℝ => normalAmplitudeKernel h i (ray (selectedAngle s) t) *
        selectedPhase s) volume a b ∧
      normalAmplitude h i (ray (selectedAngle s) b) -
        normalAmplitude h i (ray (selectedAngle s) a) =
        ∫ t : ℝ in a..b, normalAmplitudeKernel h i (ray (selectedAngle s) t) *
          selectedPhase s := by
  obtain ⟨R, hR, hd⟩ := nativeSmall_selected_amplitudes s h hn
  refine ⟨R, hR, ?_⟩
  intro a b ha hab i
  have htR (t : ℝ) (ht : t ∈ Icc a b) : R < t := ha.trans_le ht.1
  have hc : ContinuousOn (fun t : ℝ =>
      deriv (normalAmplitude h i) (ray (selectedAngle s) t) * selectedPhase s) (Icc a b) := by
    intro t ht
    exact (((hd t (htR t ht) i).1.deriv.continuousAt.comp
      (show ContinuousAt (fun u : ℝ => ray (selectedAngle s) u) t by
        unfold ray
        fun_prop)).mul continuousAt_const).continuousWithinAt
  have heq : EqOn (fun t : ℝ => normalAmplitudeKernel h i (ray (selectedAngle s) t) *
      selectedPhase s) (fun t : ℝ => deriv (normalAmplitude h i)
        (ray (selectedAngle s) t) * selectedPhase s) (Icc a b) := by
    intro t ht
    change normalAmplitudeKernel h i (ray (selectedAngle s) t) * selectedPhase s =
      deriv (normalAmplitude h i) (ray (selectedAngle s) t) * selectedPhase s
    rw [(hd t (htR t ht) i).2.deriv]
  have hi : IntervalIntegrable (fun t : ℝ =>
      normalAmplitudeKernel h i (ray (selectedAngle s) t) * selectedPhase s) volume a b :=
    (hc.congr heq).intervalIntegrable_of_Icc hab
  refine ⟨hi, ?_⟩
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hi
  intro t ht
  have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab] using ht
  exact hasDerivAt_selected_ray s t (hd t (htR t ht') i).2

end WP.Analysis.PainleveNativeParameter
