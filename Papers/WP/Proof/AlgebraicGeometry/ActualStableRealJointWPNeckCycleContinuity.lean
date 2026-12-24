import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleCorrection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Only the exponential needs to depend continuously on the initial point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


variable {Z : Type} [TopologicalSpace Z] (H : Z → ℝ → ℂ)
    (h : ∀ z, Continuous (H z))
    (he : Continuous (fun p : Z × ℝ => Complex.exp (H p.1 p.2)))

include h he in
theorem continuous_increments :
    Continuous (fun p : Z × ℝ => H p.1 p.2 - H p.1 0) := by
  let F := fun p : unitInterval × (Z × ℝ) => H p.2.1 (p.1.val * p.2.2) - H p.2.1 0
  have hF : Continuous (Complex.exp ∘ F) := by
    simp only [Function.comp_def,F,Complex.exp_sub]
    exact (he.comp (continuous_snd.fst.prodMk
      (continuous_fst.subtype_val.mul continuous_snd.snd))).div
      (he.comp (continuous_snd.fst.prodMk continuous_const)) (fun _ => Complex.exp_ne_zero _)
  let f : C(unitInterval × (Z × ℝ),{z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨Complex.exp (F p),Complex.exp_ne_zero _⟩,hF.subtype_mk _⟩
  let a : C(Z × ℝ,ℂ) := 0
  have ha : ∀ p : Z × ℝ, f (0, p) = ⟨Complex.exp (a p),Complex.exp_ne_zero _⟩ := by
    intro p
    apply Subtype.ext
    simp [f,F,a]
  have hx : F = Complex.isCoveringMap_exp.liftHomotopy f a ha := by
    apply (Complex.isCoveringMap_exp.eq_liftHomotopy_iff ha F).mpr
    refine ⟨fun p => ?_,rfl,?_⟩
    · exact ((h p.1).comp ((show Continuous fun t : unitInterval => t.val from
        continuous_subtype_val).mul
        (continuous_const (y := p.2)))).sub (continuous_const (y := H p.1 0))
    intro p
    simp [F,a]
  have hy : Continuous F := hx.symm ▸ (Complex.isCoveringMap_exp.liftHomotopy f a ha).continuous
  have ht : Continuous (fun p : Z × ℝ => F (1, p)) :=
    hy.comp (continuous_const.prodMk continuous_id)
  simpa [F] using ht

include h he in
theorem continuous_correction (k : ℝ) : Continuous (fun z => correction (H z) k) := by
  have hc : Continuous (Function.uncurry (fun z => drift (H z))) :=
    ((Complex.continuous_im.comp (continuous_increments H h he)).div_const _).sub continuous_snd
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hc 0 k).div_const k

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
