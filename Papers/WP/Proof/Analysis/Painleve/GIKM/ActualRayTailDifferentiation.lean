import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualRayVolterraFixedPoint
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! True FTC and the genuine ODE of the SAME already constructed actual fixed point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveRayColumnActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter
open PainleveInfinityActual PainleveRayActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma tailIntegral_hasDerivAt {f : ℝ → ℂ} {R r : ℝ} (hr : R < r)
    (hf : IntegrableOn f (Ioi R)) (hc : ContinuousOn f (Ici R)) :
    HasDerivAt (fun b => ∫ s : ℝ in Ioi b, f s) (-f r) r := by
  have hcAt : ContinuousAt f r := hc.continuousAt (Ici_mem_nhds hr)
  have hi : IntervalIntegrable f volume R r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr (hf.mono_set Ioc_subset_Ioi_self)
  have hm : StronglyMeasurableAtFilter f (𝓝 r) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hc.mono Ioi_subset_Ici_self) r hr
  have hD := intervalIntegral.integral_hasDerivAt_right hi hm hcAt
  have hd : HasDerivAt (fun b => (∫ s : ℝ in Ioi R, f s) - ∫ s : ℝ in R..b, f s) (-f r) r := by
    convert! (hasDerivAt_const r (∫ s : ℝ in Ioi R, f s)).sub hD using 1
    simp only [zero_sub]
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with b hb
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hf hb.le]
  abel

def rayPhaseDerivative (x : ℂ) (r : ℝ) : ℂ :=
  2 * branchRoot (r : ℂ) ^ 3 + x / (2 * branchRoot (r : ℂ))

def rayNegativeDiagonal (x : ℂ) (r : ℝ) : Mat2 :=
  !![2 * rayPhaseDerivative x r, 0; 0, 0]

lemma rayTheta_complex_hasDerivAt (x : ℂ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => infinityTheta x s) (rayPhaseDerivative x r) r :=
  (infinityTheta_hasDerivAt x (real_ray_slit hr)).comp_ofReal

lemma rayTheta_continuousOn (k : ℤ) (x : ℂ) :
    ContinuousOn (fun r : ℝ => infinityTheta x r) (Ici (rayRadius k x)) := by
  intro r hr
  exact (rayTheta_complex_hasDerivAt x ((rayRadius_pos k x).trans_le hr)).continuousAt
    |>.continuousWithinAt

lemma rayWeightedSource_continuousOn (k : ℤ) (x : ℂ) (z : RaySpace k x) :
    ContinuousOn (rayWeightedSource k x z) (Ici (rayRadius k x)) := by
  have ht := Complex.continuous_exp.comp_continuousOn
    ((rayTheta_continuousOn k x).const_mul (-2 : ℂ))
  have hs := (continuous_apply 0).comp_continuousOn (raySource_continuousOn k x z)
  exact ht.mul hs

lemma actualRayColumn_value {k : ℤ} {x : ℂ} {r : ℝ} (hr : rayRadius k x ≤ r) :
    actualRayColumn k x r = rayVolterraValue k x (actualRayFixedPoint k x) r := by
  rw [actualRayColumn, rayExtend_eq _ hr]
  have he := congrArg (fun z : RaySpace k x => z ⟨r, hr⟩) (actualRayFixedPoint_isFixedPt k x)
  exact he.symm

lemma actualRayColumn_zero_formula {k : ℤ} {x : ℂ} {r : ℝ} (hr : rayRadius k x ≤ r) :
    actualRayColumn k x r 0 = -Complex.exp (2 * infinityTheta x r) *
      (∫ s : ℝ in Ioi r, rayWeightedSource k x (actualRayFixedPoint k x) s) := by
  rw [actualRayColumn_value hr, rayVolterraValue_zero _ hr]

lemma actualRayColumn_one_formula {k : ℤ} {x : ℂ} {r : ℝ} (hr : rayRadius k x ≤ r) :
    actualRayColumn k x r 1 = 1 -
      (∫ s : ℝ in Ioi r, raySource k x (actualRayFixedPoint k x) s 1) := by
  rw [actualRayColumn_value hr, rayVolterraValue_one _ hr]

lemma actualRayColumn_zero_hasDerivAt {k : ℤ} {x : ℂ} {r : ℝ} (hr : rayRadius k x < r) :
    HasDerivAt (fun s => actualRayColumn k x s 0)
      (2 * rayPhaseDerivative x r * actualRayColumn k x r 0 +
        raySource k x (actualRayFixedPoint k x) r 0) r := by
  let z := actualRayFixedPoint k x
  have hTail := tailIntegral_hasDerivAt hr (rayWeightedSource_integrable k x z)
    (rayWeightedSource_continuousOn k x z)
  have hTheta := rayTheta_complex_hasDerivAt x ((rayRadius_pos k x).trans hr)
  have hd := (((hTheta.const_mul 2).cexp).neg).mul hTail
  have heq : (fun s => actualRayColumn k x s 0) =ᶠ[𝓝 r] fun b =>
      -Complex.exp (2 * infinityTheta x b) *
        (∫ s : ℝ in Ioi b, rayWeightedSource k x z s) := by
    filter_upwards [Ioi_mem_nhds hr] with b hb
    exact actualRayColumn_zero_formula hb.le
  apply (hd.congr_of_eventuallyEq heq).congr_deriv
  have he : Complex.exp (2 * infinityTheta x r) * Complex.exp (-2 * infinityTheta x r) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [actualRayColumn_zero_formula hr.le]
  change -(Complex.exp (2 * infinityTheta x r) * (2 * rayPhaseDerivative x r)) *
        (∫ s : ℝ in Ioi r, rayWeightedSource k x z s) +
      -Complex.exp (2 * infinityTheta x r) *
        -(Complex.exp (-2 * infinityTheta x r) * raySource k x z r 0) = _
  calc
    _ = 2 * rayPhaseDerivative x r *
        (-Complex.exp (2 * infinityTheta x r) *
          (∫ s : ℝ in Ioi r, rayWeightedSource k x z s)) +
        (Complex.exp (2 * infinityTheta x r) * Complex.exp (-2 * infinityTheta x r)) *
          raySource k x z r 0 := by ring
    _ = _ := by rw [he, one_mul]

lemma actualRayColumn_one_hasDerivAt {k : ℤ} {x : ℂ} {r : ℝ} (hr : rayRadius k x < r) :
    HasDerivAt (fun s => actualRayColumn k x s 1)
      (raySource k x (actualRayFixedPoint k x) r 1) r := by
  let z := actualRayFixedPoint k x
  have hc := (continuous_apply 1).comp_continuousOn (raySource_continuousOn k x z)
  have hTail := tailIntegral_hasDerivAt hr (raySource_one_integrable k x z) hc
  have hd : HasDerivAt (fun b => 1 - ∫ s : ℝ in Ioi b, raySource k x z s 1)
      (raySource k x z r 1) r := by
    convert! (hasDerivAt_const r (1 : ℂ)).sub hTail using 1
    simp only [zero_sub, neg_neg]
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with b hb
  exact actualRayColumn_one_formula hb.le

/-- The SAME actual Banach fixed point satisfies the true real-ray negative-column ODE. -/
theorem actualRayColumn_hasDerivAt {k : ℤ} {x : ℂ} {r : ℝ} (hr : rayRadius k x < r) :
    HasDerivAt (actualRayColumn k x)
      (rayNegativeDiagonal x r *ᵥ actualRayColumn k x r +
        infinityR5 k x (r : ℂ) *ᵥ actualRayColumn k x r) r := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [rayNegativeDiagonal, raySource, actualRayColumn, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] using actualRayColumn_zero_hasDerivAt hr
  · simpa [rayNegativeDiagonal, raySource, actualRayColumn, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two] using actualRayColumn_one_hasDerivAt hr

end WP.Analysis.PainleveRayColumnActual
