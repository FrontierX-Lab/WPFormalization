import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogDepth

/-! Compare the shrinking annuli with the logarithmic height at the collision divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge



open Poincare Boundary Pieces.Moving.FibreIntegral SmoothCurves
local notation "J" => SmoothCurves.rotation d
local notation "c" => complexify d
variable {x : RealModel d} {ρ : RealModel d → ℝ}

theorem trace_control {p : RealModel d} {f : RealModel d → ℝ}
    (hf : ContDiffAt ℝ ∞ f p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝 p, ∀ u, ‖planeTrace f u (J u) y‖ ≤ B * ‖u‖^2 := by
  let H := fderiv ℝ (fderiv ℝ f)
  let M := ‖H p‖ + 1
  have hm : 0 < M := by unfold M; positivity
  have hh : ContinuousAt H p :=
    ((hf.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).fderiv_right
      (show ∞ + 1 ≤ ∞ by simp)).continuousAt
  refine ⟨M * (1 + ‖J‖ ^ 2),by positivity,?_⟩
  filter_upwards [hh.norm.eventually (gt_mem_nhds (show ‖H p‖ < M by unfold M; linarith)),
    (hf.of_le (show 2 ≤ ∞ by simp)).eventually (by simp)] with y hy hs u
  have ht (v : E) : ‖dir v (dir v f) y‖ ≤ M * ‖v‖^2 := by
    let T := ContinuousLinearMap.apply ℝ ℝ v
    have hd := (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    change ‖fderiv ℝ (T ∘ fderiv ℝ f) y v‖ ≤ _
    rw [fderiv_comp _ T.differentiableAt hd,ContinuousLinearMap.fderiv,sq,← mul_assoc]
    exact ((H y v).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (((H y).le_opNorm v).trans (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)))
        (norm_nonneg _))
  refine (norm_add_le _ _).trans ((add_le_add (ht u) (ht (J u))).trans ?_)
  rw [mul_assoc,add_mul 1 (‖J‖ ^ 2),one_mul,← mul_pow,mul_add M]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ((J).le_opNorm u) _) hm.le)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
