import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleJoinedEndpoints

/-! Measurability and continuity of the original coefficients and columns on the joined arms. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveInfinityActual PainleveKapaevActual
open PainleveSpectralConeActual PainleveVerticalActual PainleveLowerActual
open scoped Topology Matrix.Norms.Elementwise

@[local fun_prop] private theorem measurable_saddleCpow {α : Type*} [MeasurableSpace α]
    {f : α → ℂ} (hf : Measurable f) (c : ℂ) : Measurable (fun z => f z ^ c) := by
  simp only [Complex.cpow_def]
  exact Measurable.ite (hf (measurableSet_singleton 0)) measurable_const
    (Complex.measurable_exp.comp ((Complex.measurable_log.comp hf).mul_const c))

@[local fun_prop] private theorem measurable_saddleRoot {α : Type*} [MeasurableSpace α]
    {f : α → ℂ} (hf : Measurable f) : Measurable (fun z => branchRoot (f z)) := by
  unfold branchRoot
  fun_prop

@[local fun_prop] private theorem measurable_saddleQuarter {α : Type*} [MeasurableSpace α]
    {f : α → ℂ} (hf : Measurable f) : Measurable (fun z => branchQuarter (f z)) := by
  unfold branchQuarter
  fun_prop

@[local fun_prop] private theorem measurable_saddleModelEigenvalue (a : ℝ) :
    Measurable (saddleSpectralModelEigenvalue a) := by
  unfold saddleSpectralModelEigenvalue
  fun_prop

/-- The literal phase and all four original residual entries are measurable on both joined arms. -/
theorem measurable_originalSaddleJoined_phase_and_residual {a Q θ R σ : ℝ} (hR : 0 ≤ R)
    (hσ : σ = 1 ∨ σ = -1) (hJoin : spectralConeRay R θ = saddleContour 1 (-Q)) :
    Measurable (fun t => kapaevG a (saddleJoinedPath a Q θ R σ t)) ∧
      ∀ i j, Measurable (fun t => originalSaddleJoinedResidual a Q θ R σ t i j) := by
  let Z := saddleJoinedPath a Q θ R σ
  have hZ : Measurable Z := (continuous_saddleJoinedPath hR hJoin hσ).measurable
  have hVel : Measurable (saddleJoinedVelocity a Q θ R σ) := by
    have h (t : ℝ) := saddleJoinedPath_hasDerivWithinAt (a := a) (t := t) hR hJoin hσ
    have heq (t : ℝ) : derivWithin Z (Ici t) t = saddleJoinedVelocity a Q θ R σ t :=
      (h t).derivWithin (uniqueDiffOn_Ici t t self_mem_Ici)
    simpa only [heq] using (measurable_derivWithin_Ici (f := Z))
  have hD : Measurable (fun t => deriv (saddleSpectralModelEigenvalue a) (Z t)) :=
    (measurable_deriv _).comp hZ
  refine ⟨?_, ?_⟩
  · change Measurable (fun t => kapaevG a (Z t))
    unfold kapaevG
    fun_prop
  · intro i j
    change Measurable (fun t => saddleJoinedVelocity a Q θ R σ t •
      originalSaddleModeResidual a (Z t) i j)
    simp only [smul_eq_mul, originalSaddleModeResidual, Matrix.sub_apply, Matrix.smul_apply,
      saddleExactModeLogDerivative, Matrix.add_apply]
    have hP : Measurable (fun t => saddleExactModeLogScaleDerivative 0 a (Z t)) := by
      unfold saddleExactModeLogScaleDerivative
      fun_prop
    have hS : Measurable (fun t => saddleExactModeLogShearDerivative 0 a (Z t)) := by
      unfold saddleExactModeLogShearDerivative saddleExactModeRelativeScale
      fun_prop
    have hEig : Measurable (fun t => actualSaddleSpectralEigenvalue 0 a (Z t)) := by
      unfold actualSaddleSpectralEigenvalue
      fun_prop
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;> fun_prop

/-- The actual normalized columns and the phase are continuous on the complete physical tail. -/
theorem eventually_originalSaddleJoined_matrix_continuousOn {Q θ R σ : ℝ}
    (hR : 24 ≤ R) (hθ : 0 < θ) (hθ' : θ < 2 * Real.pi / 5) (hσ : σ = 1 ∨ σ = -1)
    (hSqrt : Q ≤ Real.sqrt R) (hJoin : spectralConeRay R θ = saddleContour 1 (-Q)) :
    ∀ᶠ a : ℝ in atTop, ContinuousOn (originalSaddleJoinedMatrix a Q θ R σ) (Ici 1) ∧
      Continuous (fun t => kapaevG a (saddleJoinedPath a Q θ R σ t)) := by
  filter_upwards [eventually_original_joined_tail_admissibility (θ := θ) hR hSqrt hσ,
    eventually_gt_atTop (0 : ℝ)] with a hData ha
  let x := -6 * (a : ℂ) ^ 2
  let Z := saddleJoinedPath a Q θ R σ
  let F := if σ = 1 then actualEntireMatrix 0 x else actualLowerEntireMatrix 0 x
  have hZ : Continuous Z := continuous_saddleJoinedPath (by linarith) hJoin hσ
  refine ⟨?_, ?_⟩
  · intro t ht
    have hz := saddleJoinedPath_shift_mem_slit (Q := Q) (R := R) (t := t) ha hθ hθ' hσ
    have hA := (saddleJoinedPath_turning_gaps (Q := Q) (θ := θ) ha hR hSqrt hσ ht).1
    have ht₀ : 0 < t := zero_lt_one.trans_le ht
    have ha' : Z t - (a : ℂ) ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < (a / 2) * t ^ 2).trans_le hA)
    obtain ⟨hY, hS, _, _⟩ := hData t ht
    have hy : Z t - actualKapaevY 0 x ≠ 0 :=
      norm_pos_iff.mp ((by positivity : 0 < (a / 4) * t ^ 2).trans_le hY)
    have hs : 1 + saddleSpectralDiscriminantError 0 a / (saddleSpectralModelEigenvalue a (Z t)) ^ 2 ∈
        slitPlane := mem_slitPlane_iff.mpr (Or.inl ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hS))
    have hF : HasDerivAt F (actualLaxA 0 (Z t) x * F (Z t)) (Z t) := by
      by_cases hSig : σ = 1
      · simpa only [F, ite_eq_left hSig] using actualEntireMatrix_hasDerivAt 0 x (Z t)
      · simpa only [F, ite_eq_right hSig] using actualLowerEntireMatrix_hasDerivAt 0 x (Z t)
    have h := (original_saddleExactModeFrame_normalized_equation 0 a hz ha' hy hs hF).continuousAt
    exact (h.comp (hZ.continuousAt : ContinuousAt Z t)).continuousWithinAt
  · apply continuous_iff_continuousAt.mpr
    intro t
    have hz := saddleJoinedPath_shift_mem_slit (Q := Q) (R := R) (t := t) ha hθ hθ' hσ
    exact (kapaevG_hasDerivAt_saddle a hz).continuousAt.comp (hZ.continuousAt : ContinuousAt Z t)

end WP.Analysis.PainleveKapaevSaddleActual
