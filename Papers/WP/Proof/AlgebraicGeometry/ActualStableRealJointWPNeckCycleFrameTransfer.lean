import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleFrameLimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Transport of a centered correction between two parametrized orbits. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


variable {Y : Type} [TopologicalSpace Y] {Z : Type}

theorem Centered.transfer {b : ℝ → Y} {c : ℝ → Z} {z : Y → ℂ} {q : Z → ℂ}
    {R : Y → ℂ} {B C : ℝ} (hz : Centered b z B) (hq : Centered c q C)
    (hb : Continuous b) (he : ∀ a, ContinuousAt R (b a) ∧
      q (c a) = Complex.exp (R (b a)) * z (b a)) :
    Centered b (fun y => Complex.exp (R y) * z y) C := by
  obtain ⟨H,k,hc,he₀,hk,hper,_,hp⟩ := hz
  obtain ⟨G,l,hd,he₁,hl,_,rfl,ht⟩ := hq
  have hr : Continuous (R ∘ b) := continuous_iff_continuousAt.mpr fun a =>
    (he a).1.comp hb.continuousAt
  have hm (a) : Complex.exp (R (b a) + H a) = Complex.exp (R (b a)) * z (b a) := by
    rw [Complex.exp_add,he₀]
  have h (a : ℝ) : R (b (a+k)) + H (a+k) = R (b a) + H a + (k : ℂ) * Ω := by
    rw [hper,hp,add_assoc]
  exact ⟨fun a => R (b a) + H a,k,hr.add hc,hm,hk,hper,
    correction_congr hd (hr.add hc) hl hk ht h
      (fun a => (he₁ a).trans ((he a).2.trans (hm a).symm)),h⟩

theorem centered_tendsto_map {x : Y} {I : Type*} {l : Filter I}
    {b : I → ℝ → Y} {c : I → ℝ → Z} {z g : Y → ℂ} {q : Z → ℂ} {B C : I → ℝ}
    (hg : ∀ᶠ y in 𝓝 x, ContinuousAt g y) (hn : g x ≠ 0)
    (he : ∀ᶠ i in l, ∀ a, q (c i a) = g (b i a) * z (b i a))
    (h : ∀ᶠ i in l, Continuous (b i) ∧ Centered (b i) z (B i) ∧ Centered (c i) q (C i))
    (hb : ∀ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ a, b i a ∈ U) :
    Tendsto (fun i => C i - B i) l (𝓝 0) := by
  obtain ⟨R,hR⟩ := frame_log hg hn
  refine centered_tendsto (z := z) (q := fun y => Complex.exp (R y) * z y)
    hg hn (hR.mono fun y hy => by rw [hy.2]) ?_ hb
  filter_upwards [h,he,hb _ hR] with i hi he' hR'
  exact ⟨hi.1,hi.2.1,hi.2.1.transfer hi.2.2 hi.1
    (fun a => ⟨(hR' a).1,by rw [(hR' a).2,he' a]⟩)⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
