import Papers.WP.Proof.External.Classical.ActualForgetfulFromMarkedLines

/-! Flatten a chosen connection where a cutoff is identically one, using a local
trivialization of the actual bundle there. The underlying frames do not change. -/

noncomputable section
set_option autoImplicit false
open ContinuousAlternatingMap Filter
open scoped ContDiff Topology
namespace WP.Geometry.Cohomology

variable {I A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : OpenSmoothChartArrows I A E} {L : OpenComplexLineFrames C}

/-- A smooth cutoff inside a trivializing open. No support condition is imposed
at points outside the chart domain. -/
structure LineTrivializationCutoff (L : OpenComplexLineFrames C) where
  U : I → Set E
  isOpen : ∀ i, IsOpen (U i)
  scalar : I → E → ℂ
  smooth : ∀ i, ContDiffOn ℝ ∞ (scalar i) (U i)
  nonzero : ∀ i x, x ∈ U i → scalar i x ≠ 0
  transition : ∀ a x, x ∈ C.overlap a → x ∈ U (C.source a) →
    C.arrow a x ∈ U (C.target a) →
    scalar (C.source a) x = L.changeFrame a x * scalar (C.target a) (C.arrow a x)
  weight : I → E → ℝ
  regular : ∀ i, ContDiffOn ℝ ∞ (weight i) (C.chart i)
  supported : ∀ i x, x ∈ C.chart i → x ∉ U i → weight i =ᶠ[𝓝 x] 0
  agrees : ∀ a x, x ∈ C.overlap a → weight (C.source a) x = weight (C.target a) (C.arrow a x)

namespace LineTrivializationCutoff

variable (P : LineTrivializationCutoff L)

theorem mem_of_ne {i : I} {x : E} (hx : x ∈ C.chart i) (h : P.weight i x ≠ 0) :
    x ∈ P.U i := by
  by_contra hn
  exact h (P.supported i x hx hn).eq_of_nhds

theorem gauge_change (a : A) {x : E} (hx : x ∈ C.overlap a)
    (h : P.weight (C.source a) x ≠ 0) :
    complexLineGaugeForm (P.scalar (C.source a)) x =
      (complexLineGaugeForm (P.scalar (C.target a)) (C.arrow a x)).compContinuousLinearMap
        (fderiv ℝ (C.arrow a) x) + complexLineGaugeForm (L.changeFrame a) x := by
  have hs := P.mem_of_ne (C.overlapSub a hx) h
  have ht := P.mem_of_ne (C.mapsTo a hx) (by rwa [← P.agrees a x hx])
  have hf := ((C.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hx))
  have hg := ((L.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hx))
  have hl := (P.smooth _).contDiffAt ((P.isOpen _).mem_nhds ht)
  have he : P.scalar (C.source a) =ᶠ[𝓝 x] fun y =>
      L.changeFrame a y * P.scalar (C.target a) (C.arrow a y) := by
    filter_upwards [(C.overlapOpen a).mem_nhds hx, (P.isOpen _).mem_nhds hs,
      hf.continuousAt.preimage_mem_nhds ((P.isOpen _).mem_nhds ht)] with y hy hy₁ hy₂
    exact P.transition a y hy hy₁ hy₂
  rw [add_comm, ← complexLineGaugeForm_mul_pullback _ _ _ (hf.differentiableAt (by simp))
    (hg.differentiableAt (by simp)) (hl.differentiableAt (by simp))
    (L.nonzero a x hx) (P.nonzero _ _ ht)]
  simp only [complexLineGaugeForm, P.transition a x hx hs ht, he.fderiv_eq (𝕜 := ℝ)]

end LineTrivializationCutoff

end WP.Geometry.Cohomology
