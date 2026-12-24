import Papers.WP.Proof.Geometry.KleinChartDifferential
import Papers.WP.Proof.Geometry.CompactConvexSurfaceBoundaryCharts
import Papers.WP.Proof.Geometry.ActualChartConeTiling
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Moving a vertex half-corner into the original edge's common Klein
coordinates preserves its transverse orientation, including at the
written differential used for local rail interpolation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet WP.Geometry.EuclideanConvexFan

private theorem cross_pos_smul_iff (u v : ℂ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    0 < cross (s • u) (t • v) ↔ 0 < cross u v := by
  rw [cross_smul_left, cross_smul_right, mul_pos_iff_of_pos_left hs, mul_pos_iff_of_pos_left ht]

private theorem exists_klein_displacement (z : ℍ) (v : ℂ) :
    ∃ (t : ℝ) (q : ℍ), 0 < t ∧ klein q - klein z = t • v := by
  have hOpen : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
  have hz : klein z ∈ ball (0 : ℂ) 1 := by simpa using klein_norm_lt_one z
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hz)
  obtain ⟨t,ht,hv⟩ := exists_positive_scaled_direction (klein z) v ε hε
  let q : ℍ := kleinHomeomorph.symm ⟨klein z + t • v,hsub hv⟩
  have hq : klein q = klein z + t • v := congrArg Subtype.val
    (kleinHomeomorph.apply_symm_apply ⟨klein z + t • v,hsub hv⟩)
  exact ⟨t,q,ht,by rw [hq,add_sub_cancel_left]⟩

/-- The genuine deck change between the vertex and edge lifts preserves
positive real cross products on the actual Klein differential. -/
theorem actual_deck_klein_derivative_cross_pos_iff (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (z : ℍ) (u v : ℂ) :
    let g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))
    0 < cross (kleinChartDerivative g (klein z) u) (kleinChartDerivative g (klein z) v) ↔
      0 < cross u v := by
  dsimp only
  let g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))
  let D := kleinChartDerivative g (klein z)
  obtain ⟨s,p,hs,hS⟩ := exists_klein_displacement z u
  obtain ⟨t,q,ht,hT⟩ := exists_klein_displacement z v
  let rp := kleinActionDenom g (klein p) / kleinActionDenom g (klein z)
  let rq := kleinActionDenom g (klein q) / kleinActionDenom g (klein z)
  have hp : 0 < rp := div_pos (kleinActionDenom_pos g _ (klein_norm_lt_one p))
    (kleinActionDenom_pos g _ (klein_norm_lt_one z))
  have hq : 0 < rq := div_pos (kleinActionDenom_pos g _ (klein_norm_lt_one q))
    (kleinActionDenom_pos g _ (klein_norm_lt_one z))
  have hD (w : ℍ) : D (klein w - klein z) =
      (kleinActionDenom g (klein w) / kleinActionDenom g (klein z)) •
        (klein (γ • w) - klein (γ • z)) := by
    have hw := kleinChartDerivative_chord g (klein z) (klein w)
      (klein_norm_lt_one z).le (klein_norm_lt_one w).le
    rw [kleinAction_klein,kleinAction_klein] at hw
    exact hw
  have hP : s • D u = rp • (klein (γ • p) - klein (γ • z)) := by
    rw [←map_smul,←hS]
    exact hD p
  have hQ : t • D v = rq • (klein (γ • q) - klein (γ • z)) := by
    rw [←map_smul,←hT]
    exact hD q
  change 0 < cross (D u) (D v) ↔ 0 < cross u v
  calc
    0 < cross (D u) (D v) ↔ 0 < cross (s • D u) (t • D v) :=
      (cross_pos_smul_iff _ _ hs ht).symm
    _ ↔ 0 < cross (klein (γ • p) - klein (γ • z)) (klein (γ • q) - klein (γ • z)) := by
      rw [hP,hQ]
      exact cross_pos_smul_iff _ _ hp hq
    _ ↔ 0 < cross (klein p - klein z) (klein q - klein z) :=
      WP.Geometry.HyperbolicModel.ConvexDomain.actual_deck_klein_orient_pos_iff Γ γ z p q
    _ ↔ 0 < cross u v := by
      rw [hS,hT]
      exact cross_pos_smul_iff _ _ hs ht

/-- The rational original Klein transition is strictly differentiable
throughout the finite disk, with its existing actual differential. -/
theorem hasStrictFDerivAt_actual_kleinAction (g : GL (Fin 2) ℝ) (x : ℂ) (h : ‖x‖ < 1) :
    HasStrictFDerivAt (kleinAction g) (kleinChartDerivative g x) x := by
  have hd : ContDiff ℝ 1 (kleinActionDenom g) := by
    unfold kleinActionDenom
    simp only [← Complex.reCLM_apply, ← Complex.imCLM_apply]
    fun_prop
  have hn : ContDiff ℝ 1 (kleinActionNumer g) := by
    have hc : ContDiff ℝ 1 (fun w : ℂ =>
        (((kleinActionNumer g w).re : ℝ) : ℂ) +
          (((kleinActionNumer g w).im : ℝ) : ℂ) * Complex.I) := by
      dsimp only [kleinActionNumer]
      simp only [← Complex.reCLM_apply, ← Complex.imCLM_apply, ← Complex.ofRealCLM_apply]
      fun_prop
    convert hc using 1
    funext w
    exact (Complex.re_add_im (kleinActionNumer g w)).symm
  have hden := (kleinActionDenom_pos g x h).ne'
  have hC : ContDiffAt ℝ 1 (kleinAction g) x :=
    (hd.contDiffAt.inv hden).smul hn.contDiffAt
  exact hC.hasStrictFDerivAt' (hasFDerivAt_kleinAction g x hden) (by norm_num)

end WP.V5.Stage1.GeodesicNeighborhood
