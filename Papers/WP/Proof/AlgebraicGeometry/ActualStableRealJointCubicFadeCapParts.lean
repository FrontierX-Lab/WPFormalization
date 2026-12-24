import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCapPair

/-! Integrate by parts against the derivative of a radial cutoff inside one chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology WP.External Filter MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d : ℕ}
local notation "E" => RealModel d

variable {U : Set (RealModel d)} {Q T : RealModel d → Alt d 2}
    {η : RealModel d → Alt d 1} {w : RealModel d → ℝ}

theorem chart_bend_parts {a : ℝ} (ha : 0 < a) (hd : 1 < d) (ho : IsOpen U) (hw : Test w U)
    (hq : ∀ y ∈ U, Differentials Q 0 y) (ht : ∀ y ∈ U, Differentials η T y)
    {χ f : E → ℝ} (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ f y)
    (hχ : ∀ y ∈ U, χ =ᶠ[𝓝 y] fun z => 1 - f z) :
    (∫ y, w y * bendLinear (Q y) (η y) (fderiv ℝ f y) (-T y)) =
      ∫ y, χ y * (bendLinear (Q y) (η y) (fderiv ℝ w y) (-T y) +
        w y * capSquare (Q y) (T y)) := by
  let L := fun y => w y * bendLinear (Q y) (η y) (fderiv ℝ f y) (-T y)
  let R := fun y => χ y * (bendLinear (Q y) (η y) (fderiv ℝ w y) (-T y) +
    w y * capSquare (Q y) (T y))
  have hl : Integrable L := Weak.weighted hw fun y hy =>
    chart_bend_continuous ha hd (hq y hy) (ht y hy) ((hf y hy).continuousAt_fderiv (by simp))
  obtain ⟨hu,hv⟩ := chart_tail_test hw hf hχ
  have h := chart_bend_zero ha hd ho hu hq ht
  have he : (fun y => bendLinear (Q y) (η y) (fderiv ℝ (w * χ) y) (-T y) +
      (w * χ) y * capSquare (Q y) (T y)) = R - L := by
    funext y
    rw [hv, chart_bend_pair ha hd, Pi.mul_apply, Pi.sub_apply]
    unfold R L
    ring
  dsimp only at h
  rw [he] at h
  have hr : Integrable R := by simpa only [sub_add_cancel] using h.1.add hl
  exact (sub_eq_zero.mp ((integral_sub hr hl).symm.trans h.2)).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
