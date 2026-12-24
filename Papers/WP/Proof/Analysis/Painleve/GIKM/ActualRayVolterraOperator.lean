import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualPositiveRayKernel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The genuine actual Green-tail operator on a complete bounded continuous function space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveRayActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter PainleveInfinityActual
open scoped Topology Matrix.Norms.Elementwise

abbrev RaySpace (k : ℤ) (x : ℂ) := BoundedContinuousFunction (Ici (rayRadius k x)) Vec2

def rayExtend (k : ℤ) (x : ℂ) (z : RaySpace k x) (s : ℝ) : Vec2 :=
  z ⟨max (rayRadius k x) s, mem_Ici.mpr (le_max_left _ _)⟩

def raySource (k : ℤ) (x : ℂ) (z : RaySpace k x) (s : ℝ) : Vec2 :=
  infinityR5 k x (s : ℂ) *ᵥ rayExtend k x z s

def rayGreenTerm (k : ℤ) (x : ℂ) (z : RaySpace k x) (r s : ℝ) : Vec2 :=
  rayKernel x r s *ᵥ raySource k x z s

def rayGreenIntegral (k : ℤ) (x : ℂ) (z : RaySpace k x) (r : ℝ) : Vec2 :=
  ∫ s : ℝ in Ioi r, rayGreenTerm k x z r s

def rayVolterraValue (k : ℤ) (x : ℂ) (z : RaySpace k x) (r : ℝ) : Vec2 :=
  rayUnit - rayGreenIntegral k x z r

lemma rayExtend_norm (k : ℤ) (x : ℂ) (z : RaySpace k x) (s : ℝ) :
    ‖rayExtend k x z s‖ ≤ ‖z‖ := z.norm_coe_le_norm _

lemma rayExtend_continuous (k : ℤ) (x : ℂ) (z : RaySpace k x) :
    Continuous (rayExtend k x z) := by
  have hc : Continuous (fun s : ℝ => (⟨max (rayRadius k x) s, mem_Ici.mpr (le_max_left _ _)⟩ :
      Ici (rayRadius k x))) := (continuous_const.max continuous_id).subtype_mk _
  exact z.continuous.comp hc

lemma continuousOn_mat2_mulVec {A : ℝ → Mat2} {v : ℝ → Vec2} {S : Set ℝ}
    (hA : ContinuousOn A S) (hv : ContinuousOn v S) :
    ContinuousOn (fun s => A s *ᵥ v s) S := by
  apply continuousOn_pi.mpr
  intro i
  have ha j := (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hA)
  have hvec j := (continuous_apply j).comp_continuousOn hv
  have hh := ((ha 0).mul (hvec 0)).add ((ha 1).mul (hvec 1))
  convert! hh using 1
  funext s
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma raySource_continuousOn (k : ℤ) (x : ℂ) (z : RaySpace k x) :
    ContinuousOn (raySource k x z) (Ici (rayRadius k x)) :=
  continuousOn_mat2_mulVec (rayResidual_continuousOn k x) (rayExtend_continuous k x z).continuousOn

lemma rayGreenTerm_continuousOn (k : ℤ) (x : ℂ) (z : RaySpace k x) (r : ℝ) :
    ContinuousOn (rayGreenTerm k x z r) (Ici (rayRadius k x)) :=
  continuousOn_mat2_mulVec (rayKernel_continuousOn k x r) (raySource_continuousOn k x z)

lemma raySource_norm {k : ℤ} {x : ℂ} (z : RaySpace k x) {s : ℝ}
    (hs : rayRadius k x ≤ s) :
    ‖raySource k x z s‖ ≤ (2 * rayL k x * ‖z‖) * s ^ (-3 / 2 : ℝ) := by
  apply (mat2_mulVec_bound _ _).trans
  calc
    _ ≤ 2 * (rayL k x * s ^ (-3 / 2 : ℝ)) * ‖rayExtend k x z s‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rayResidual_bound hs)
        (by norm_num)) (norm_nonneg _)
    _ ≤ 2 * (rayL k x * s ^ (-3 / 2 : ℝ)) * ‖z‖ := by
      apply mul_le_mul_of_nonneg_left (rayExtend_norm k x z s)
      exact mul_nonneg (by norm_num) (mul_nonneg (rayL_nonneg k x)
        (Real.rpow_nonneg ((rayRadius_pos k x).trans_le hs).le _))
    _ = _ := by ring

lemma rayGreenTerm_norm {k : ℤ} {x : ℂ} (z : RaySpace k x) {r s : ℝ}
    (hr : rayRadius k x ≤ r) (hrs : r ≤ s) :
    ‖rayGreenTerm k x z r s‖ ≤ (2 * rayL k x * ‖z‖) * s ^ (-3 / 2 : ℝ) :=
  (rayKernel_mulVec_bound (rayRadius_phase k x) hr hrs _).trans (raySource_norm z (hr.trans hrs))

/-- The actual vector tail integral is well-defined; no integrability input is requested. -/
lemma rayGreenTerm_integrable {k : ℤ} {x : ℂ} (z : RaySpace k x) {r : ℝ}
    (hr : rayRadius k x ≤ r) : IntegrableOn (rayGreenTerm k x z r) (Ioi r) := by
  have hr0 := (rayRadius_pos k x).trans_le hr
  apply ((ray_power_integrable hr0).const_mul (2 * rayL k x * ‖z‖)).mono'
  · exact ((rayGreenTerm_continuousOn k x z r).mono
      (fun s hs => hr.trans hs.le)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact rayGreenTerm_norm z hr hs.le

/-- Literal kernel tail budget; only the matrix-vector multiplication contributes factor TWO. -/
lemma rayGreenIntegral_norm {k : ℤ} {x : ℂ} (z : RaySpace k x) {r : ℝ}
    (hr : rayRadius k x ≤ r) :
    ‖rayGreenIntegral k x z r‖ ≤ 4 * rayL k x * ‖z‖ / Real.sqrt r := by
  have hr0 := (rayRadius_pos k x).trans_le hr
  calc
    _ ≤ ∫ s : ℝ in Ioi r, (2 * rayL k x * ‖z‖) * s ^ (-3 / 2 : ℝ) := by
      apply norm_integral_le_of_norm_le ((ray_power_integrable hr0).const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact rayGreenTerm_norm z hr hs.le
    _ = _ := by rw [integral_const_mul, ray_power_integral hr0]; ring

lemma rayGreenTerm_sub (k : ℤ) (x : ℂ) (z w : RaySpace k x) (r s : ℝ) :
    rayGreenTerm k x (z - w) r s = rayGreenTerm k x z r s - rayGreenTerm k x w r s := by
  simp only [rayGreenTerm, raySource, rayExtend, BoundedContinuousFunction.sub_apply,
    Matrix.mulVec_sub]

lemma rayGreenIntegral_sub {k : ℤ} {x : ℂ} (z w : RaySpace k x) {r : ℝ}
    (hr : rayRadius k x ≤ r) :
    rayGreenIntegral k x (z - w) r = rayGreenIntegral k x z r - rayGreenIntegral k x w r := by
  simp only [rayGreenIntegral, rayGreenTerm_sub]
  exact integral_sub (rayGreenTerm_integrable z hr) (rayGreenTerm_integrable w hr)

lemma rayVolterraValue_sub {k : ℤ} {x : ℂ} (z w : RaySpace k x) {r : ℝ}
    (hr : rayRadius k x ≤ r) :
    rayVolterraValue k x z r - rayVolterraValue k x w r = -rayGreenIntegral k x (z - w) r := by
  rw [rayGreenIntegral_sub z w hr]
  unfold rayVolterraValue
  abel

lemma rayGreenTerm_zero_component (k : ℤ) (x : ℂ) (z : RaySpace k x) (r s : ℝ) :
    rayGreenTerm k x z r s 0 =
      Complex.exp (-2 * (infinityTheta x s - infinityTheta x r)) * raySource k x z s 0 := by
  simp [rayGreenTerm, rayKernel, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma rayGreenTerm_one_component (k : ℤ) (x : ℂ) (z : RaySpace k x) (r s : ℝ) :
    rayGreenTerm k x z r s 1 = raySource k x z s 1 := by
  simp [rayGreenTerm, rayKernel, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma rayGreenIntegral_component {k : ℤ} {x : ℂ} (z : RaySpace k x) {r : ℝ}
    (hr : rayRadius k x ≤ r) (i : Fin 2) :
    rayGreenIntegral k x z r i = ∫ s : ℝ in Ioi r, rayGreenTerm k x z r s i := by
  exact ((ContinuousLinearMap.proj i : Vec2 →L[ℂ] ℂ).integral_comp_comm
    (rayGreenTerm_integrable z hr)).symm

def rayWeightedSource (k : ℤ) (x : ℂ) (z : RaySpace k x) (s : ℝ) : ℂ :=
  Complex.exp (-2 * infinityTheta x s) * raySource k x z s 0

lemma rayWeightedSource_integrable (k : ℤ) (x : ℂ) (z : RaySpace k x) :
    IntegrableOn (rayWeightedSource k x z) (Ioi (rayRadius k x)) := by
  have hc := (ContinuousLinearMap.proj 0 : Vec2 →L[ℂ] ℂ).integrable_comp
    (rayGreenTerm_integrable z (le_refl (rayRadius k x)))
  have he : rayWeightedSource k x z = fun s =>
      Complex.exp (-2 * infinityTheta x (rayRadius k x)) *
        rayGreenTerm k x z (rayRadius k x) s 0 := by
    funext s
    rw [rayGreenTerm_zero_component]
    unfold rayWeightedSource
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [he]
  exact hc.const_mul _

lemma raySource_one_integrable (k : ℤ) (x : ℂ) (z : RaySpace k x) :
    IntegrableOn (fun s => raySource k x z s 1) (Ioi (rayRadius k x)) := by
  have hc := (ContinuousLinearMap.proj 1 : Vec2 →L[ℂ] ℂ).integrable_comp
    (rayGreenTerm_integrable z (le_refl (rayRadius k x)))
  change IntegrableOn (fun s => rayGreenTerm k x z (rayRadius k x) s 1) _ at hc
  simpa only [rayGreenTerm_one_component] using hc

lemma rayVolterraValue_zero {k : ℤ} {x : ℂ} (z : RaySpace k x) {r : ℝ}
    (hr : rayRadius k x ≤ r) :
    rayVolterraValue k x z r 0 = -Complex.exp (2 * infinityTheta x r) *
      (∫ s : ℝ in Ioi r, rayWeightedSource k x z s) := by
  change (0 : ℂ) - rayGreenIntegral k x z r 0 = _
  rw [zero_sub, rayGreenIntegral_component z hr 0]
  have he : (fun s => rayGreenTerm k x z r s 0) = fun s =>
      Complex.exp (2 * infinityTheta x r) * rayWeightedSource k x z s := by
    funext s
    rw [rayGreenTerm_zero_component]
    unfold rayWeightedSource
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [he, integral_const_mul]
  ring

lemma rayVolterraValue_one {k : ℤ} {x : ℂ} (z : RaySpace k x) {r : ℝ}
    (hr : rayRadius k x ≤ r) :
    rayVolterraValue k x z r 1 = 1 - (∫ s : ℝ in Ioi r, raySource k x z s 1) := by
  change (1 : ℂ) - rayGreenIntegral k x z r 1 = _
  rw [rayGreenIntegral_component z hr 1]
  simp only [rayGreenTerm_one_component]

/-- Continuity is proved from real tail primitives, not assumed as a function-space field. -/
lemma rayVolterraValue_continuousOn (k : ℤ) (x : ℂ) (z : RaySpace k x) :
    ContinuousOn (rayVolterraValue k x z) (Ici (rayRadius k x)) := by
  have hTheta : ContinuousOn (fun r : ℝ => infinityTheta x r) (Ici (rayRadius k x)) := by
    intro r hr
    have hr0 := (rayRadius_pos k x).trans_le hr
    exact (infinityTheta_hasDerivAt x (real_ray_slit hr0)).comp_ofReal.continuousAt
      |>.continuousWithinAt
  have hw := (rayWeightedSource_integrable k x z).continuousOn_Ici_primitive_Ioi
  have hs := (raySource_one_integrable k x z).continuousOn_Ici_primitive_Ioi
  apply continuousOn_pi.mpr
  intro i
  fin_cases i
  · have he := Complex.continuous_exp.comp_continuousOn (hTheta.const_mul (2 : ℂ))
    exact (he.neg.mul hw).congr (fun r hr => rayVolterraValue_zero z hr)
  · exact (continuousOn_const.sub hs).congr (fun r hr => rayVolterraValue_one z hr)

end WP.Analysis.PainleveRayActual
