import Papers.WP.Proof.Geometry.ActualCuspCutoff.HyperbolicSegment
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.MeasureTheory.Group.Action

/-! A jointly Borel selection of the actual smooth hyperbolic geodesic. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.PlanarCutoffs

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicCollar

local instance instMeasurableSpaceSpecialLinearGroupFinOfNatNatReal_wPFormalization : MeasurableSpace SL(2,ℝ) :=
  inferInstanceAs (MeasurableSpace {A : Matrix (Fin 2) (Fin 2) ℝ // A.det = 1})
local instance instBorelSpaceSpecialLinearGroupFinOfNatNatReal_wPFormalization : BorelSpace SL(2,ℝ) :=
  inferInstanceAs (BorelSpace {A : Matrix (Fin 2) (Fin 2) ℝ // A.det = 1})

private def pairCenter (z w : ℍ) : ℝ :=
  (z.re^2+z.im^2 - (w.re^2+w.im^2)) / (2*(z.re-w.re))

private def pairRadius (z w : ℍ) : ℝ :=
  Real.sqrt ((z.re-pairCenter z w)^2+z.im^2)

private theorem pairRadius_pos (z w : ℍ) : 0 < pairRadius z w := by
  unfold pairRadius
  positivity

private theorem pairCircle (z w : ℍ) (h : z.re ≠ w.re) :
    (z.re-pairCenter z w)^2+z.im^2 = pairRadius z w ^ 2 ∧
    (w.re-pairCenter z w)^2+w.im^2 = pairRadius z w ^ 2 := by
  have he : pairCenter z w * (2*(z.re-w.re)) =
      z.re^2+z.im^2 - (w.re^2+w.im^2) := by
    rw [pairCenter,div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h))]
  rw [pairRadius,Real.sq_sqrt (by positivity)]
  exact ⟨rfl,by nlinarith only [he]⟩

private def pairAxisFrame (z w : ℍ) : SL(2,ℝ) :=
  @ite (SL(2,ℝ)) (z.re = w.re) (Classical.propDecidable _)
    ⟨!![1,-z.re;0,1],by norm_num⟩
    (endpointFrame (pairCenter z w-pairRadius z w) (pairCenter z w+pairRadius z w)
      (by linarith [pairRadius_pos z w]))⁻¹

private theorem pairAxisFrame_eq (z w : ℍ) (h : z.re = w.re) :
    pairAxisFrame z w = ⟨!![1,-z.re;0,1],by norm_num⟩ :=
  @ite_eq_left _ (Classical.propDecidable _) h _ _ _

private theorem pairAxisFrame_ne (z w : ℍ) (h : z.re ≠ w.re) :
    pairAxisFrame z w =
      (endpointFrame (pairCenter z w-pairRadius z w) (pairCenter z w+pairRadius z w)
        (by linarith [pairRadius_pos z w]))⁻¹ :=
  @ite_eq_right _ (Classical.propDecidable _) h _ _ _

private theorem pairAxisFrame_axis (z w : ℍ) :
    (pairAxisFrame z w • z).re = 0 ∧ (pairAxisFrame z w • w).re = 0 := by
  by_cases h : z.re = w.re
  · let A : SL(2,ℝ) := ⟨!![1,-z.re;0,1],by norm_num⟩
    have he : pairAxisFrame z w = A := pairAxisFrame_eq z w h
    rw [he]
    constructor <;> rw [specialLinear_smul_re] <;> simp [A,h]
  · let c := pairCenter z w
    let r := pairRadius z w
    have hEndpoints : c-r < c+r := by linarith only [pairRadius_pos z w]
    rw [pairAxisFrame_ne z w h]
    change (((endpointFrame (c-r) (c+r) hEndpoints)⁻¹) • z).re = 0 ∧
      (((endpointFrame (c-r) (c+r) hEndpoints)⁻¹) • w).re = 0
    obtain ⟨hz,hw⟩ := pairCircle z w h
    change (z.re-c)^2+z.im^2 = r^2 at hz
    change (w.re-c)^2+w.im^2 = r^2 at hw
    exact ⟨(endpointFrame_inv_re_eq_zero_iff (c-r) (c+r) hEndpoints z).mpr (by
      nlinarith only [hz]),(endpointFrame_inv_re_eq_zero_iff (c-r) (c+r) hEndpoints w).mpr (by
      nlinarith only [hw])⟩

private theorem measurable_pairAxisFrame :
    Measurable (fun q : ℍ × ℍ => pairAxisFrame q.1 q.2) := by
  let x (q : ℍ × ℍ) := pairCenter q.1 q.2-pairRadius q.1 q.2
  let y (q : ℍ × ℍ) := pairCenter q.1 q.2+pairRadius q.1 q.2
  let S : Set (ℍ × ℍ) := {q | q.1.re = q.2.re}
  have hS : MeasurableSet S := measurableSet_eq_fun
    (UpperHalfPlane.continuous_re.measurable.comp measurable_fst)
    (UpperHalfPlane.continuous_re.measurable.comp measurable_snd)
  have hx : Measurable x := by dsimp [x,pairCenter,pairRadius]; fun_prop
  have hy : Measurable y := by dsimp [y,pairCenter,pairRadius]; fun_prop
  let A (q : ℍ × ℍ) : Matrix (Fin 2) (Fin 2) ℝ := !![1,-q.1.re;0,1]
  let B (q : ℍ × ℍ) : Matrix (Fin 2) (Fin 2) ℝ :=
    !![1,-x q;-(1/(y q-x q)),y q/(y q-x q)]
  have hA : Measurable A := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    fin_cases i <;> fin_cases j
    all_goals simp [A]
    all_goals fun_prop
  have hB : Measurable B := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    fin_cases i <;> fin_cases j <;> simp [B] <;> fun_prop
  have hMat : Measurable (fun q : ℍ × ℍ => (pairAxisFrame q.1 q.2).val) := by
    classical
    have he (q : ℍ × ℍ) : (pairAxisFrame q.1 q.2).val = S.piecewise A B q := by
      by_cases h : q.1.re = q.2.re
      · rw [Set.piecewise_eq_of_mem S A B (show q ∈ S from h)]
        rw [pairAxisFrame_eq q.1 q.2 h]
      · rw [Set.piecewise_eq_of_notMem S A B (show q ∉ S from h)]
        rw [pairAxisFrame_ne q.1 q.2 h]
        exact endpointFrame_inv_val (x q) (y q) _
    simp_rw [he]
    exact hA.piecewise hS hB
  exact hMat.subtype_mk

/-- The actual constant-speed geodesic has a canonical joint Borel choice
in both endpoints and its original real parameter. -/
def borelHyperbolicSegment (z w : ℍ) (t : ℝ) : ℍ :=
  originalAxisSegment (pairAxisFrame z w) z w t

theorem measurable_borelHyperbolicSegment :
    Measurable (fun q : (ℍ × ℍ) × ℝ => borelHyperbolicSegment q.1.1 q.1.2 q.2) := by
  let F (q : (ℍ × ℍ) × ℝ) := pairAxisFrame q.1.1 q.1.2
  have hF : Measurable F := measurable_pairAxisFrame.comp measurable_fst
  have ha := (UpperHalfPlane.continuous_im.measurable.comp
    (hF.smul measurable_fst.fst)).log
  have hb := (UpperHalfPlane.continuous_im.measurable.comp
    (hF.smul measurable_fst.snd)).log
  exact hF.inv.smul (isometry_axis.continuous.measurable.comp (ha.add (measurable_snd.mul (hb.sub ha))))

theorem borelHyperbolicSegment_spec (z w : ℍ) :
    let γ := borelHyperbolicSegment z w
    γ 0 = z ∧ γ 1 = w ∧ ContDiff ℝ 1 (fun t => (γ t : ℂ)) ∧
    (∀ s t : ℝ, dist (γ s) (γ t) = |s-t| * dist z w) ∧
    ∀ t : ℝ, ‖fderiv ℝ (fun s => (γ s : ℂ)) t 1‖ = (γ t).im*dist z w :=
  originalAxisSegment_spec (pairAxisFrame z w) z w (pairAxisFrame_axis z w).1
    (pairAxisFrame_axis z w).2

end WP.V5.Spectral.PlanarCutoffs
