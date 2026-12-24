import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleFrameTransfer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Period corrections have zero limiting difference on open line sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)


open WP.Geometry.Cohomology

theorem Centered.reparametrize {Y Z : Type} {b : ℝ → Y} {c : ℝ → Z}
    {z : Y → ℂ} {q : Z → ℂ} {B : ℝ} (h : Centered b z B)
    (f : Y → Z) (hf : ∀ a, c a = f (b a)) (he : ∀ a, q (c a) = z (b a)) :
    Centered c q B := by
  obtain ⟨H,k,hc,he',hk,hper,hb,hp⟩ := h
  refine ⟨H,k,hc,fun a => (he' a).trans (he a).symm,hk,?_,hb,hp⟩
  intro a
  rw [hf,hper,hf]

theorem centered_tendsto_arrow {I A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : OpenSmoothChartArrows I A E} {L : OpenComplexLineFrames C}
    (σ : OpenLineSection L) (a : A) (x : E) (hx : x ∈ C.overlap a)
    {J : Type*} {l : Filter J} {b c : J → ℝ → E} {B D : J → ℝ}
    (h : ∀ᶠ i in l, Continuous (b i) ∧ Centered (b i) (σ.coord (C.source a)) (B i) ∧
      Centered (c i) (σ.coord (C.target a)) (D i))
    (he : ∀ᶠ i in l, ∀ s, c i s = C.arrow a (b i s))
    (hb : ∀ U ∈ 𝓝 x, ∀ᶠ i in l, ∀ s, b i s ∈ U) :
    Tendsto (fun i => D i - B i) l (𝓝 0) := by
  have hg : ∀ᶠ y in 𝓝 x, ContinuousAt (L.changeFrame a) y :=
    ((C.overlapOpen a).eventually_mem hx).mono fun _ hy =>
      (L.smooth a).continuousOn.continuousAt ((C.overlapOpen a).mem_nhds hy)
  refine centered_tendsto_map hg (L.nonzero a x hx) ?_ h hb
  filter_upwards [he,hb _ ((C.overlapOpen a).mem_nhds hx)] with i hi hi' s
  rw [hi s,σ.transform a _ (hi' s)]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
