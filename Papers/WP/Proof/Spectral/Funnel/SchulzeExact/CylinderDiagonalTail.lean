import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PinchingCylinderDiagonal
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! The elementary end correction uses the common measure in the
physical signed area coordinate. The separated power majorant controls
both the deleted deck repetitions and the unbounded radial integration. -/

noncomputable section
set_option autoImplicit false

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace WP.V5.Spectral.SchulzeExact

private abbrev Repetitions := {n : ℤ // n ≠ 0}

private theorem displacement_pos (ell : ℝ≥0) (a : ℝ) (ha : 0 < a) (n : Repetitions) :
    0 < pinchingCylinderDiagonalDisplacement ell a n.val := by
  have hn : (n.val : ℝ) ≠ 0 := by exact_mod_cast n.property
  exact (sq_pos_of_ne_zero (mul_ne_zero ha.ne' hn)).trans_le
    (pinchingCylinderDiagonalDisplacement_lower ell a n.val ell.property)

private theorem displacement_rpow_majorant (ell : ℝ≥0) (a r : ℝ) (ha : 0 < a)
    (hr : 0 ≤ r) (n : Repetitions) :
    pinchingCylinderDiagonalDisplacement ell a n.val ^ (-r) ≤
      a ^ (-(2 * r)) * |(n.val : ℝ)| ^ (-(2 * r)) := by
  have hn : (n.val : ℝ) ≠ 0 := by exact_mod_cast n.property
  calc
    _ ≤ ((a * (n.val : ℝ)) ^ 2) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_ne_zero (mul_ne_zero ha.ne' hn))
        (pinchingCylinderDiagonalDisplacement_lower ell a n.val ell.property) (neg_nonpos.mpr hr)
    _ = ((a * |(n.val : ℝ)|) ^ 2) ^ (-r) := by rw [mul_pow,mul_pow,sq_abs]
    _ = (a * |(n.val : ℝ)|) ^ (-(2 * r)) := by
      rw [← Real.rpow_natCast_mul (mul_nonneg ha.le (abs_nonneg _))]
      congr 1
      push_cast
      ring
    _ = _ := Real.mul_rpow ha.le (abs_nonneg _)

/-- If the free kernel has the usual bound in the positive distance
variable, the exact nonidentity elementary-cylinder diagonal integral is
jointly continuous all the way to its parabolic endpoint. -/
theorem pinching_cylinder_diagonal_weighted_tail_continuous {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (K : X → ℝ → ℂ)
    (hK : ContinuousOn (uncurry K) (Set.univ ×ˢ Ioi (0 : ℝ)))
    (A C r : ℝ) (hA : 0 < A) (hC : 0 ≤ C) (hr : 1 / 2 < r)
    (hKBound : ∀ x t, A ^ 2 ≤ t → ‖K x t‖ ≤ C * t ^ (-r))
    (W : ℝ≥0 → ℝ → ℝ) (hWeights : Continuous (uncurry W))
    (hWeightBound : ∀ ell a, ‖W ell a‖ ≤ 1) :
    Continuous (fun p : ℝ≥0 × X => ∫ a in Ioi A, (W p.1 a : ℂ) * ∑' n : Repetitions,
      K p.2 (pinchingCylinderDiagonalDisplacement p.1 a n.val)) := by
  let μ : Measure ℝ := volume.restrict (Ioi A)
  let w : Repetitions → ℝ := fun n => |(n.val : ℝ)| ^ (-(2 * r))
  let b (a : ℝ) := C * a ^ (-(2 * r))
  let V := ∑' n, w n
  let D (n : Repetitions) (p : ℝ≥0 × X) (a : ℝ) :=
    K p.2 (pinchingCylinderDiagonalDisplacement p.1 a n.val)
  let F (p : ℝ≥0 × X) (a : ℝ) := ∑' n, D n p a
  have hW : Summable w := (Real.summable_abs_int_rpow (show 1 < 2 * r by linarith)).comp_injective
    Subtype.val_injective
  have hDB (n : Repetitions) (p : ℝ≥0 × X) (a : ℝ) (ha : A < a) :
      ‖D n p a‖ ≤ b a * w n := by
    have ha₀ : 0 < a := hA.trans ha
    have hN : (1 : ℝ) ≤ |(n.val : ℝ)| := by exact_mod_cast Int.one_le_abs n.property
    have hSmall : A ^ 2 ≤ pinchingCylinderDiagonalDisplacement p.1 a n.val := by
      have hBig : A ≤ a * |(n.val : ℝ)| := ha.le.trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hN ha₀.le)
      calc
        _ ≤ (a * |(n.val : ℝ)|) ^ 2 := (sq_le_sq₀ hA.le (by positivity)).mpr hBig
        _ = (a * (n.val : ℝ)) ^ 2 := by rw [mul_pow,mul_pow,sq_abs]
        _ ≤ _ := pinchingCylinderDiagonalDisplacement_lower p.1 a n.val p.1.property
    calc
      _ ≤ C * (pinchingCylinderDiagonalDisplacement p.1 a n.val) ^ (-r) :=
        hKBound _ _ hSmall
      _ ≤ C * (a ^ (-(2 * r)) * w n) := mul_le_mul_of_nonneg_left
        (displacement_rpow_majorant p.1 a r ha₀ (by linarith) n) hC
      _ = _ := (mul_assoc _ _ _).symm
  let T := (ℝ≥0 × X) × Ioi A
  have hDCont (n : Repetitions) : Continuous (fun p : T => D n p.1 p.2.val) := by
    let B (p : T) := (p.1.2, pinchingCylinderDiagonalDisplacement p.1.1 p.2.val n.val)
    have hDis : Continuous
        (fun p : T => pinchingCylinderDiagonalDisplacement p.1.1 p.2.val n.val) :=
      (continuous_pinchingCylinderDiagonalDisplacement n.val).comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd))
    have hB : Continuous B := (continuous_snd.comp continuous_fst).prodMk hDis
    exact hK.comp_continuous hB fun p => ⟨mem_univ _,
      displacement_pos p.1.1 _ (hA.trans p.2.property) n⟩
  have hBMono (a : ℝ) (ha : A < a) : b a ≤ b A :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hA ha.le (by linarith)) hC
  have hJoint : Continuous (fun p : T => F p.1 p.2.val) := by
    apply continuous_tsum hDCont (hW.mul_left (b A))
    intro n p
    exact (hDB n p.1 p.2.val p.2.property).trans
      (mul_le_mul_of_nonneg_right (hBMono p.2.val p.2.property) (Real.rpow_nonneg (abs_nonneg _) _))
  have hBound (p : ℝ≥0 × X) (a : ℝ) (ha : A < a) : ‖F p a‖ ≤ b a * V := by
    have hAbs : Summable (fun n => ‖D n p a‖) :=
      (hW.mul_left (b a)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hDB n p a ha)
    calc
      _ ≤ ∑' n, ‖D n p a‖ := norm_tsum_le_tsum_norm hAbs
      _ ≤ ∑' n, b a * w n := hAbs.tsum_le_tsum (fun n => hDB n p a ha) (hW.mul_left (b a))
      _ = _ := tsum_mul_left
  have hBInt : Integrable (fun a => b a * V) μ :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -(2 * r) < -1) hA).const_mul C).mul_const V
  let G (p : ℝ≥0 × X) (a : ℝ) := (W p.1 a : ℂ) * F p a
  refine continuous_of_dominated (μ := μ) (F := G) (bound := fun a => b a * V) ?_ ?_ hBInt ?_
  · intro p
    have hCont : ContinuousOn (F p) (Ioi A) :=
      continuousOn_iff_continuous_domRestrict.mpr
        (hJoint.comp (continuous_const.prodMk continuous_id))
    have hContCoeff : Continuous (fun a : ℝ => (W p.1 a : ℂ)) :=
      Complex.continuous_ofReal.comp (hWeights.comp (continuous_const.prodMk continuous_id))
    exact (hContCoeff.continuousOn.mul hCont).aestronglyMeasurable measurableSet_Ioi
  · intro p
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    change ‖((W p.1 a : ℝ) : ℂ) * F p a‖ ≤ _
    rw [norm_mul,Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hWeightBound _ _)).trans (hBound p a ha)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have hMap : Continuous (fun p : ℝ≥0 × X => (p, (⟨a, ha⟩ : Ioi A))) :=
      continuous_id.prodMk continuous_const
    have hCoeff : Continuous (fun p : ℝ≥0 × X => (W p.1 a : ℂ)) :=
      Complex.continuous_ofReal.comp (hWeights.comp (continuous_fst.prodMk continuous_const))
    exact hCoeff.mul (hJoint.comp hMap)

/-- The unweighted physical tail is the original specialization. -/
theorem pinching_cylinder_diagonal_tail_continuous {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (K : X → ℝ → ℂ)
    (hK : ContinuousOn (uncurry K) (Set.univ ×ˢ Ioi (0 : ℝ)))
    (A C r : ℝ) (hA : 0 < A) (hC : 0 ≤ C) (hr : 1 / 2 < r)
    (hKBound : ∀ x t, A ^ 2 ≤ t → ‖K x t‖ ≤ C * t ^ (-r)) :
    Continuous (fun p : ℝ≥0 × X => ∫ a in Ioi A, ∑' n : Repetitions,
      K p.2 (pinchingCylinderDiagonalDisplacement p.1 a n.val)) := by
  simpa only [Complex.ofReal_one,one_mul] using
    pinching_cylinder_diagonal_weighted_tail_continuous K hK A C r hA hC hr hKBound
      (fun _ _ => 1) continuous_const (fun _ _ => by simp)

end WP.V5.Spectral.SchulzeExact
