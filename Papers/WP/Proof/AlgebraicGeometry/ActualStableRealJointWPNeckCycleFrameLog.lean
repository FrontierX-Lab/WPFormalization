import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleFrame
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! A branch near any nonvanishing complex transition and its averaged increment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


variable {Y : Type} [TopologicalSpace Y] {x : Y}

theorem frame_log {g : Y → ℂ} (hg : ∀ᶠ y in 𝓝 x, ContinuousAt g y) (hn : g x ≠ 0) :
    ∃ R : Y → ℂ, ∀ᶠ y in 𝓝 x, ContinuousAt R y ∧ Complex.exp (R y) = g y := by
  let R := fun y => Complex.log (g y / g x) + Complex.log (g x)
  refine ⟨R,?_⟩
  have h : g x / g x ∈ Complex.slitPlane := by
    rw [div_self hn]
    exact Complex.one_mem_slitPlane
  filter_upwards [hg,(hg.self_of_nhds.div_const (g x)).eventually
    (Complex.isOpen_slitPlane.eventually_mem h)] with y hy h'
  refine ⟨((Complex.contDiffAt_log (n := 1) h').continuousAt.comp
    (f := fun z => g z / g x) (hy.div_const (g x))).add continuousAt_const,?_⟩
  unfold R
  rw [Complex.exp_add,Complex.exp_log (Complex.slitPlane_ne_zero h'),
    Complex.exp_log hn,div_mul_cancel₀ _ hn]

def Centered (b : ℝ → Y) (z : Y → ℂ) (B : ℝ) : Prop :=
  ∃ (H : ℝ → ℂ) (k : ℝ), Continuous H ∧ (∀ a, Complex.exp (H a) = z (b a)) ∧
    0 < k ∧ Periodic b k ∧ B = correction H k ∧ ∀ a, H (a + k) = H a + (k : ℂ) * Ω

theorem Centered.change_frame {b : ℝ → Y} {z q R : Y → ℂ} {B C : ℝ}
    (hz : Centered b z B) (hq : Centered b q C)
    (hb : Continuous b)
    (he : ∀ a, ContinuousAt R (b a) ∧ q (b a) = Complex.exp (R (b a)) * z (b a)) :
    ∃ k : ℝ, 0 < k ∧ Periodic b k ∧ C - B =
      (∫ a in (0 : ℝ)..k, (R (b a)).im / (2 * Real.pi)) / k -
        (R (b 0)).im / (2 * Real.pi) := by
  obtain ⟨H,k,hc,hez,hk,hper,rfl,hp⟩ := hz
  obtain ⟨G,l,hd,heq,hl,_,rfl,ht⟩ := hq
  have hc' : Continuous (R ∘ b) := continuous_iff_continuousAt.mpr fun a =>
    (he a).1.comp hb.continuousAt
  refine ⟨k,hk,hper,correction_frame hc hd hc' hk hl hp ht
    (fun a => congrArg R (hper a)) ?_⟩
  intro a
  rw [heq a,hez a]
  exact (he a).2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
