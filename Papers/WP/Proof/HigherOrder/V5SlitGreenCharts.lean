import Papers.WP.Proof.HigherOrder.V5SlitGreenNumericalGeometry
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

set_option maxHeartbeats 2400000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter InnerProductSpace
open WP.V5.Task2.HigherOrder.Repr2
open scoped Topology

lemma slit_green_of_any_root (w q : ℂ) (hq : q^2=w^2-1) :
    slitGreen w=Real.log (max ‖w+q‖ ‖w-q‖) := by
  have hs : q^2=(Complex.sqrt (w^2-1))^2 := hq.trans (slit_principal_sqrt_square _).symm
  rcases eq_or_eq_neg_of_sq_eq_sq q (Complex.sqrt (w^2-1)) hs with he | he
  · rw [he]
    rfl
  · rw [he,←sub_eq_add_neg,sub_neg_eq_add,max_comm]
    rfl

/-- Ordinary local analytic square roots, normalized at the actual point.
The algebraic square identity is global; only regularity is local. -/
lemma slit_local_root_chart (w : ℂ) (hw : w^2-1≠0) (q0 : ℂ) (hq0 : q0^2=w^2-1) :
    ∃ q : ℂ → ℂ,AnalyticAt ℂ q w ∧ q w=q0 ∧ ∀ z:ℂ,(q z)^2=z^2-1 := by
  let q : ℂ → ℂ := fun z=>q0*Complex.sqrt ((z^2-1)/(w^2-1))
  have hunit : AnalyticAt ℂ (fun z:ℂ=>(z^2-1)/(w^2-1)) w := by fun_prop
  have harg : (w^2-1)/(w^2-1) ∈ Complex.slitPlane := by simp only [div_self hw];norm_num [Complex.slitPlane]
  have hs : AnalyticAt ℂ Complex.sqrt ((w^2-1)/(w^2-1)) :=
    Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane _ harg
  refine ⟨q,analyticAt_const.mul (hs.comp (f:=fun z:ℂ=>(z^2-1)/(w^2-1)) (x:=w) hunit),?_,?_⟩
  · dsimp only [q]
    simp [div_self hw,Complex.sqrt]
  · intro z
    dsimp only [q]
    rw [mul_pow,slit_principal_sqrt_square,hq0]
    field_simp

lemma slit_green_continuous : Continuous slitGreen := by
  apply continuous_iff_continuousAt.mpr
  intro w
  by_cases hw : w^2-1=0
  · have hs : ContinuousAt (fun z:ℂ=>Complex.sqrt (z^2-1)) w :=
      (Complex.continuousAt_sqrt (Or.inl (by rw [hw];simp))).comp (by fun_prop)
    have hm : ContinuousAt (fun z:ℂ=>max ‖z+Complex.sqrt (z^2-1)‖ ‖z-Complex.sqrt (z^2-1)‖) w :=
      (continuousAt_id.add hs).norm.max (continuousAt_id.sub hs).norm
    exact (Real.continuousAt_log (zero_lt_one.trans_le (slit_max_root_norm_ge_one w)).ne').comp
      (f:=fun z:ℂ=>max ‖z+Complex.sqrt (z^2-1)‖ ‖z-Complex.sqrt (z^2-1)‖) (x:=w) hm
  · obtain ⟨q,hqa,_hqval,hqsq⟩ := slit_local_root_chart w hw (Complex.sqrt (w^2-1)) (slit_principal_sqrt_square _)
    have hm : ContinuousAt (fun z:ℂ=>max ‖z+q z‖ ‖z-q z‖) w :=
      (continuousAt_id.add hqa.continuousAt).norm.max (continuousAt_id.sub hqa.continuousAt).norm
    have hpos : 0 < max ‖w+q w‖ ‖w-q w‖ := by
      have hs : max ‖w+q w‖ ‖w-q w‖=
          max ‖w+Complex.sqrt (w^2-1)‖ ‖w-Complex.sqrt (w^2-1)‖ := by
        have hsq : (q w)^2=(Complex.sqrt (w^2-1))^2 := (hqsq w).trans (slit_principal_sqrt_square _).symm
        rcases eq_or_eq_neg_of_sq_eq_sq (q w) (Complex.sqrt (w^2-1)) hsq with h | h
        · rw [h]
        · rw [h,←sub_eq_add_neg,sub_neg_eq_add,max_comm]
      rw [hs]
      exact zero_lt_one.trans_le (slit_max_root_norm_ge_one w)
    have hc := (Real.continuousAt_log hpos.ne').comp
      (f:=fun z:ℂ=>max ‖z+q z‖ ‖z-q z‖) (x:=w) hm
    change ContinuousAt (fun z:ℂ=>Real.log (max ‖z+q z‖ ‖z-q z‖)) w at hc
    have he : slitGreen=(fun z:ℂ=>Real.log (max ‖z+q z‖ ‖z-q z‖)) :=
      funext fun z=>slit_green_of_any_root z (q z) (hqsq z)
    rwa [←he] at hc

end WP.HigherOrder.V5
