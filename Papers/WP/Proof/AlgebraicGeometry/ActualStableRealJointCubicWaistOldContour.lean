import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldCompare
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A single simple pole on a filled old disc contributes its residue times the log increment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Metric Set Filter MeasureTheory
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

theorem waist_log_real_deriv {X D : ℝ → ℂ} {s : ℝ} {v : ℂ}
    (hD : ContinuousAt D s) (he : ∀ᶠ t in 𝓝 s, Complex.exp (D t) = X t)
    (hx : HasDerivAt X v s) : HasDerivAt D (v / X s) s := by
  have hi : ContinuousAt (fun t => (D t - D s).im) s :=
    Complex.continuous_im.continuousAt.comp (hD.sub continuousAt_const)
  have hm : (D s - D s).im ∈ Ioo (-π) π := by
    simpa using (show (0 : ℝ) ∈ Ioo (-π) π from ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos⟩)
  have hn : X s ≠ 0 := he.self_of_nhds.symm.trans_ne (Complex.exp_ne_zero _)
  have h : D =ᶠ[𝓝 s] fun t => Complex.log (X t / X s) + D s := by
    filter_upwards [he,hi.eventually (isOpen_Ioo.mem_nhds hm)] with t ht hs
    rw [← ht,← he.self_of_nhds,← Complex.exp_sub,Complex.log_exp hs.1 hs.2.le,sub_add_cancel]
  have hh : X s / X s ∈ Complex.slitPlane := by rw [div_self hn]; simp
  have hd := ((hx.div_const (X s)).clog_real hh).add_const (D s)
  rw [div_self hn,div_one] at hd
  exact hd.congr_of_eventuallyEq h

variable {r L : ℝ} {A B : ℂ} {X V D : ℝ → ℂ} {F P : ℂ → ℂ}

set_option maxHeartbeats 600000 in
-- Checking the mixed real and complex chain rule together with the integral is costly.
theorem waist_contour (hL : 0 < L) (hB : B ∈ ball (0 : ℂ) r)
    (hF : AnalyticOnNhd ℂ F (ball 0 r))
    (hx : ∀ s ∈ Icc 0 L, HasDerivAt X (V s) s) (hv : ContinuousOn V (Icc 0 L))
    (ho : ∀ s ∈ Icc 0 L, X s ∈ ball (0 : ℂ) r) (hp : X L = X 0)
    (hf : ∀ s ∈ Icc 0 L, F (X s) = (X s - B) * P (X s))
    (hD : ContinuousOn D (Icc 0 L))
    (he : ∀ s ∈ Icc 0 L, Complex.exp (D s) = X s - B) :
    IntervalIntegrable (fun s => P (X s) * V s) volume 0 L ∧
      (∫ s in (0 : ℝ)..L, P (X s) * V s) = (D L - D 0) * F B := by
  have hh := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hB)).mpr hF.differentiableOn
  obtain ⟨J,hJ⟩ := hh.isExactOn_ball
  have hn (s : ℝ) (hs : s ∈ Icc 0 L) : X s - B ≠ 0 := by
    rw [← he s hs]
    exact Complex.exp_ne_zero _
  have hc : ContinuousOn X (Icc 0 L) := fun s hs => (hx s hs).continuousAt.continuousWithinAt
  have hu : ContinuousOn (fun s => P (X s)) (Icc 0 L) := by
    refine ((hF.continuousOn.comp hc ho).div (hc.sub continuousOn_const) hn).congr ?_
    intro s hs
    change P (X s) = F (X s) / (X s - B)
    rw [hf s hs,mul_div_cancel_left₀ _ (hn s hs)]
  have hi : IntervalIntegrable (fun s => P (X s) * V s) volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc hL.le (hu.mul hv)
  refine ⟨hi,?_⟩
  have hj : ContinuousOn J (ball 0 r) := fun z hz => (hJ z hz).continuousAt.continuousWithinAt
  have hQ : ContinuousOn (fun s => J (X s) + D s * F B) (Icc 0 L) :=
    (hj.comp hc ho).add (hD.mul continuousOn_const)
  have hd : ∀ s ∈ Ioo 0 L, HasDerivAt (fun t => J (X t) + D t * F B) (P (X s) * V s) s := by
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have hm := mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self
    have hl : HasDerivAt D (V s / (X s - B)) s :=
      waist_log_real_deriv (hD.continuousAt hm) (eventually_of_mem hm he)
        ((hx s hs').sub_const B)
    have hg := ((hJ _ (ho _ hs')).comp s (hx s hs')).add (hl.mul_const (F B))
    have ht : (X s - B) * dslope F B (X s) = F (X s) - F B := sub_smul_dslope F B (X s)
    rw [hf s hs'] at ht
    have hw : dslope F B (X s) * V s + V s / (X s - B) * F B = P (X s) * V s := by
      have hP : P (X s) = dslope F B (X s) + F B / (X s - B) := by
        apply mul_left_cancel₀ (hn s hs')
        rw [mul_add,mul_div_cancel₀ _ (hn s hs'),ht,sub_add_cancel]
      rw [hP]
      ring
    rw [hw] at hg
    exact hg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL.le hQ hd hi,hp]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
