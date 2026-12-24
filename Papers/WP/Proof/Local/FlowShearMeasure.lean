import Papers.WP.Proof.Local.FlowPivot

/-! A one-dimensional slice formula for the invariant measure of a frame event. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.ConformalWitness.Hopf
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar
open scoped Pointwise

local instance frameHaar : Measure.IsHaarMeasure modelFrameHaar :=
  WP.V5.Local.FrameHaar.fixedFrameHaarGeometry.haar
local instance frameRightHaar : Measure.IsMulRightInvariant modelFrameHaar :=
  psl_haar_isMulRightInvariant _

def slide (A : Set PSL2) (R : ℝ) (x : PSL2) :=
  {s : ℝ | s ∈ Icc (-R) R ∧ x * dn s ∈ A}

theorem slice_formula {A : Set PSL2} (hA : MeasurableSet A) (R : ℝ) :
    (∫⁻ x, volume (slide A R x) ∂modelFrameHaar) =
      ENNReal.ofReal (2 * R) * modelFrameHaar A := by
  let D := {p : PSL2 × ℝ | p.2 ∈ Icc (-R) R ∧ p.1 * dn p.2 ∈ A}
  have hD : MeasurableSet D :=
    (measurable_snd measurableSet_Icc).inter (hA.preimage
      (show Measurable (fun p : PSL2 × ℝ => p.1 * dn p.2) by fun_prop))
  have e (t : ℝ) :
      modelFrameHaar ((fun x => (x, t)) ⁻¹' D) =
        (Icc (-R) R).indicator (fun _ => modelFrameHaar A) t := by
    by_cases ht : t ∈ Icc (-R) R
    · rw [indicator_of_mem ht]
      have : (fun x => (x, t)) ⁻¹' D = (fun x => x * dn t) ⁻¹' A := by
        ext; simp only [D, mem_preimage, mem_ofPred_eq, ht, true_and]
      rw [this, measure_preimage_mul_right]
    · have : (fun x => (x, t)) ⁻¹' D = ∅ := by
        exact eq_empty_of_forall_notMem fun _ hx => ht hx.1
      rw [this, measure_empty, indicator_of_notMem ht]
  change (∫⁻ x, volume (Prod.mk x ⁻¹' D) ∂modelFrameHaar) = _
  rw [← Measure.prod_apply hD, Measure.prod_apply_symm hD]
  simp_rw [e]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    show R - -R = 2 * R by ring, mul_comm]

theorem slice_upper {A K : Set PSL2} (hA : MeasurableSet A) (hK : IsCompact K)
    (h : A ⊆ K) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ x, volume (slide A 1 x) ≤ ENNReal.ofReal (2 * c)) :
    modelFrameHaar.real A ≤ c * modelFrameHaar.real (K * (dn '' Icc (-1) 1)⁻¹) := by
  let B := K * (dn '' Icc (-1) 1)⁻¹
  have hB : IsCompact B := hK.mul (isCompact_Icc.image continuous_dn).inv
  have hi : ENNReal.ofReal (2 * 1) * modelFrameHaar A ≤
      ENNReal.ofReal (2 * c) * modelFrameHaar B := by
    rw [← slice_formula hA, ← setLIntegral_const, ← lintegral_indicator hB.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact bound x
    · have e : slide A 1 x = ∅ := by
        refine eq_empty_of_forall_notMem fun s hs => hx ?_
        exact ⟨_, h hs.2, (dn s)⁻¹, inv_mem_inv.mpr (mem_image_of_mem _ hs.1),
          mul_inv_cancel_right x _⟩
      rw [e, measure_empty]
      exact bot_le
  have hfin : ENNReal.ofReal (2 * c) * modelFrameHaar B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB.measure_lt_top.ne
  have ht := ENNReal.toReal_mono hfin hi
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by positivity)] at ht
  change _ ≤ c * (modelFrameHaar B).toReal
  unfold Measure.real
  linarith

theorem slice_lower {A B : Set PSL2} (hA : MeasurableSet A) (hfin : modelFrameHaar A ≠ ⊤)
    (hB : MeasurableSet B) {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (bound : ∀ x ∈ B, ENNReal.ofReal (2 * c) ≤ volume (slide A R x)) :
    c * modelFrameHaar.real B ≤ R * modelFrameHaar.real A := by
  have hi : ENNReal.ofReal (2 * c) * modelFrameHaar B ≤
      ENNReal.ofReal (2 * R) * modelFrameHaar A := by
    rw [← slice_formula hA, ← setLIntegral_const, ← lintegral_indicator hB]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact bound x hx
    · rw [indicator_of_notMem hx]
      exact bot_le
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hi
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at ht
  unfold Measure.real
  linarith

end WP.V5.Local.ConformalWitness.Hopf
