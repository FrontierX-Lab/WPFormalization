import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.StablePinchingAreaChart
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PinchingUpperTriangularFrame
import Papers.WP.Proof.Spectral.Funnel.WordDefinitions
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction

/-! The true marked word has a continuous, unit-width frame at the end
where its original hyperbolic quotient becomes a cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving

def literalPinchingMarkedWord (s : ℝ) : SL(2, ℝ) :=
  let w := 2 * Real.cosh (s/4)
  parabolicA w * parabolicB w

/-- The fixed frame of the actual endpoint fixed point `1`. In this
frame the marked inverse has width one at the cusp. -/
def literalPinchingEndpointFrame : SL(2, ℝ) :=
  let q := Real.sqrt 2
  ⟨!![q,0;q,q⁻¹],by
    rw [Matrix.det_fin_two]
    change q*q⁻¹-0*q=1
    rw [zero_mul,sub_zero,mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']⟩

private def literalPinchingEndpointDeck (s : ℝ) : SL(2, ℝ) :=
  let w := 2 * Real.cosh (s/4)
  ⟨!![w-1,w/2;2*(w^2-2*w),w^2-w-1],by
    rw [Matrix.det_fin_two]
    change (w-1)*(w^2-w-1)-(w/2)*(2*(w^2-2*w))=1
    ring⟩

private theorem normalized_marked_word_entry (s : ℝ) :
    0 < literalPinchingEndpointDeck s 0 1 := by
  change 0 < (2*Real.cosh (s/4))/2
  positivity

private theorem normalized_marked_word_trace (s : ℝ) :
    Matrix.trace (literalPinchingEndpointDeck s).val = Real.exp (s/2)+(Real.exp (s/2))⁻¹ := by
  rw [Matrix.trace_fin_two]
  change (2*Real.cosh (s/4)-1) + ((2*Real.cosh (s/4))^2-2*Real.cosh (s/4)-1) = _
  have hcosh : Real.cosh (s/2) = 2*Real.cosh (s/4)^2-1 := by
    rw [show s/2=(s/4)+(s/4) by ring,Real.cosh_add]
    nlinarith only [Real.cosh_sq_sub_sinh_sq (s/4)]
  rw [← Real.exp_neg]
  have h := Real.cosh_eq (s/2)
  nlinarith only [hcosh,h]

private theorem literal_pinching_endpoint_deck_eq (s : ℝ) :
    (-((literalPinchingMarkedWord s)⁻¹)) * literalPinchingEndpointFrame =
      literalPinchingEndpointFrame * literalPinchingEndpointDeck s := by
  let q := Real.sqrt 2
  let w := 2 * Real.cosh (s/4)
  have hq : q ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hq2 : q^2 = 2 := Real.sq_sqrt (by norm_num)
  have hWord : (literalPinchingMarkedWord s).val = !![1-w^2,w;-w,1] := by
    change !![1,w;0,1] * !![1,0;-w,1] = _
    rw [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hInv : (-((literalPinchingMarkedWord s)⁻¹)).val = !![-1,w;-w,w^2-1] := by
    rw [Matrix.SpecialLinearGroup.coe_neg,Matrix.SpecialLinearGroup.coe_inv,hWord,Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  apply Subtype.ext
  change (-((literalPinchingMarkedWord s)⁻¹)).val * !![q,0;q,q⁻¹] =
    !![q,0;q,q⁻¹] * !![w-1,w/2;2*(w^2-2*w),w^2-w-1]
  rw [hInv,Matrix.mul_fin_two,Matrix.mul_fin_two]
  change !![-1*q+w*q,-1*0+w*q⁻¹;-w*q+(w^2-1)*q,-w*0+(w^2-1)*q⁻¹] =
    !![q*(w-1)+0*(2*(w^2-2*w)),q*(w/2)+0*(w^2-w-1);
      q*(w-1)+q⁻¹*(2*(w^2-2*w)),q*(w/2)+q⁻¹*(w^2-w-1)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hq]
  all_goals (try rw [hq2]) <;> ring

/-- This actual frame stays continuous through zero while conjugating
the inverse of the literal pinching word to the unit-period affine map. -/
def literalPinchingWorldFrame (s : ℝ) : SL(2, ℝ) :=
  literalPinchingEndpointFrame * pinchingUpperTriangularFrame (literalPinchingEndpointDeck s)
    (Real.exp (s/2)) (normalized_marked_word_entry s)

private theorem continuous_literal_pinching_endpoint_deck : Continuous literalPinchingEndpointDeck := by
  apply Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.continuous_iff.mpr
  apply continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j
  · change Continuous (fun s : ℝ => 2 * Real.cosh (s/4)-1)
    fun_prop
  · change Continuous (fun s : ℝ => (2 * Real.cosh (s/4))/2)
    fun_prop
  · change Continuous (fun s : ℝ => 2*((2 * Real.cosh (s/4))^2-2*(2 * Real.cosh (s/4))))
    fun_prop
  · change Continuous (fun s : ℝ => (2 * Real.cosh (s/4))^2-(2 * Real.cosh (s/4))-1)
    fun_prop

theorem continuous_literal_pinching_world_frame : Continuous literalPinchingWorldFrame :=
  continuous_const.mul (pinching_upper_triangular_frame_continuous literalPinchingEndpointDeck
    (fun s => Real.exp (s/2)) continuous_literal_pinching_endpoint_deck
    (Real.continuous_exp.comp (continuous_id.div_const 2)) normalized_marked_word_entry)

theorem literal_pinching_world_frame_zero : literalPinchingWorldFrame 0 = literalPinchingEndpointFrame := by
  have h00 : literalPinchingEndpointDeck 0 0 0 = 1 := by norm_num [literalPinchingEndpointDeck]
  have h01 : literalPinchingEndpointDeck 0 0 1 = 1 := by norm_num [literalPinchingEndpointDeck]
  have h := pinching_upper_triangular_frame_unit_cusp _ h00 h01
  unfold literalPinchingWorldFrame
  simpa [h]

theorem literal_pinching_world_frame_conjugacy (s : ℝ) :
    (-((literalPinchingMarkedWord s)⁻¹)) * literalPinchingWorldFrame s =
      literalPinchingWorldFrame s * pinchingUpperTriangularDeck (Real.exp (s/2)) (Real.exp_ne_zero _) := by
  unfold literalPinchingWorldFrame
  rw [← mul_assoc,literal_pinching_endpoint_deck_eq,mul_assoc,
    pinching_upper_triangular_frame_conjugacy _ _ (Real.exp_ne_zero _) _ (normalized_marked_word_trace s),
    ← mul_assoc]

/-- The exact lift in the original marked group, on the retained side
where the endpoint is the actual parabolic area chart. -/
def literalPinchingWorldPoint (s a t : ℝ) (hs : 0 ≤ s) (ha : 0 < a) : ℍ :=
  literalPinchingWorldFrame s • stablePinchingAreaPoint s a t hs ha

theorem continuous_literal_pinching_world_point :
    Continuous (fun p : {p : ℝ × ℝ × ℝ // 0 ≤ p.1 ∧ 0 < p.2.1} =>
      literalPinchingWorldPoint p.val.1 p.val.2.1 p.val.2.2 p.property.1 p.property.2) := by
  let T := {p : ℝ × ℝ × ℝ // 0 ≤ p.1 ∧ 0 < p.2.1}
  let F (p : T) := literalPinchingWorldFrame p.val.1
  let P (p : T) := stablePinchingAreaPoint p.val.1 p.val.2.1 p.val.2.2 p.property.1 p.property.2
  have hF : Continuous F := continuous_literal_pinching_world_frame.comp (continuous_fst.comp continuous_subtype_val)
  have hP : Continuous P := UpperHalfPlane.isEmbedding_coe.isInducing.continuous_iff.mpr
    stable_pinching_area_chart_continuousOn.restrict
  exact hF.smul hP

theorem literal_pinching_world_point_zero (a t : ℝ) (ha : 0 < a) :
    literalPinchingWorldPoint 0 a t le_rfl ha =
      literalPinchingEndpointFrame • (⟨⟨t,a⁻¹⟩, inv_pos.mpr ha⟩ : ℍ) := by
  unfold literalPinchingWorldPoint
  rw [literal_pinching_world_frame_zero]
  congr 1
  exact UpperHalfPlane.ext (stable_pinching_area_chart_zero _ _ ha)

end WP.V5.Spectral.SchulzeExact
