import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasQuotientChernClass
import Papers.WP.Proof.Analysis.Cohomology.ActualComplexLineSmoothGauge

/-! The curvature class of an actual complex line is invariant under smooth
changes of its chart presentation. -/

noncomputable section
set_option autoImplicit false

open Filter ContinuousAlternatingMap
open scoped ContDiff Topology

namespace WP.Geometry.Cohomology

variable {ι A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : OpenSmoothChartArrows ι A E}

/-- A smooth isomorphism between descriptions of a complex line on the same open charts. -/
structure OpenComplexLineFrameIso (L M : OpenComplexLineFrames C) where
  scalar : ι → E → ℂ
  smooth : ∀ i, ContDiffOn ℝ ∞ (scalar i) (C.chart i)
  nonzero : ∀ i x, x ∈ C.chart i → scalar i x ≠ 0
  compatible : ∀ a x, x ∈ C.overlap a → L.changeFrame a x * scalar (C.source a) x =
      M.changeFrame a x * scalar (C.target a) (C.arrow a x)

namespace OpenComplexLineFrameIso

variable {L M : OpenComplexLineFrames C} (Q : OpenComplexLineFrameIso L M)

private theorem contDiffAt_scalar (i : ι) {x : E} (hx : x ∈ C.chart i) :
    ContDiffAt ℝ ∞ (Q.scalar i) x := (Q.smooth i).contDiffAt ((C.chartOpen i).mem_nhds hx)

private theorem gauge_compatible (a : A) {x : E} (hx : x ∈ C.overlap a) :
    complexLineGaugeForm (L.changeFrame a) x + complexLineGaugeForm (Q.scalar (C.source a)) x =
      complexLineGaugeForm (M.changeFrame a) x +
        (complexLineGaugeForm (Q.scalar (C.target a)) (C.arrow a x)).compContinuousLinearMap
          (fderiv ℝ (C.arrow a) x) := by
  have hL := (L.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hx)
  have hM := (M.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hx)
  have hU := (C.smooth a).contDiffAt ((C.overlapOpen a).mem_nhds hx)
  have hS := Q.contDiffAt_scalar (C.source a) (C.overlapSub a hx)
  have hT := Q.contDiffAt_scalar (C.target a) (C.mapsTo a hx)
  have hEq : (fun y => L.changeFrame a y * Q.scalar (C.source a) y) =ᶠ[𝓝 x]
      fun y => M.changeFrame a y * Q.scalar (C.target a) (C.arrow a y) := by
    filter_upwards [(C.overlapOpen a).mem_nhds hx] with y hy
    exact Q.compatible a y hy
  rw [← complexLineGaugeForm_mul _ _ (hL.differentiableAt (by simp))
      (hS.differentiableAt (by simp)) (L.nonzero a x hx) (Q.nonzero _ x (C.overlapSub a hx)),
    ← complexLineGaugeForm_mul_pullback _ _ _ (hU.differentiableAt (by simp))
      (hM.differentiableAt (by simp)) (hT.differentiableAt (by simp)) (M.nonzero a x hx)
      (Q.nonzero _ _ (C.mapsTo a hx))]
  simp only [complexLineGaugeForm, Q.compatible a x hx, hEq.fderiv_eq (𝕜 := ℝ)]

/-- Transfer the original connection by the logarithmic derivative of the isomorphism. -/
def transport (D : OpenComplexLineConnection C L) : OpenComplexLineConnection C M where
  localForm i x := D.localForm i x + complexLineGaugeForm (Q.scalar i) x
  smooth i := (D.smooth i).add (by
    intro x hx
    exact (contDiffAt_complexLineGaugeForm (Q.contDiffAt_scalar i hx)
      (Q.nonzero i x hx)).contDiffWithinAt)
  changeLocal a x hx := by
    have hGauge := Q.gauge_compatible a hx
    let P : (E [⋀^Fin 1]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℂ) :=
      compContinuousLinearMapCLM (fderiv ℝ (C.arrow a) x)
    change D.localForm (C.source a) x + complexLineGaugeForm (Q.scalar (C.source a)) x =
      P (D.localForm (C.target a) (C.arrow a x) +
        complexLineGaugeForm (Q.scalar (C.target a)) (C.arrow a x)) +
        complexLineGaugeForm (M.changeFrame a) x
    rw [D.changeLocal a x hx, _root_.map_add]
    change P (D.localForm (C.target a) (C.arrow a x)) + complexLineGaugeForm (L.changeFrame a) x +
      complexLineGaugeForm (Q.scalar (C.source a)) x = _
    rw [add_assoc, hGauge]
    let targetForm := P (D.localForm (C.target a) (C.arrow a x))
    let targetGauge := P (complexLineGaugeForm (Q.scalar (C.target a)) (C.arrow a x))
    let frameGauge := complexLineGaugeForm (M.changeFrame a) x
    change targetForm + (frameGauge + targetGauge) = (targetForm + targetGauge) + frameGauge
    ac_rfl

/-- The normalized curvature is identical after the genuine change of line frames. -/
theorem curvature_transport (D : OpenComplexLineConnection C L) :
    (Q.transport D).curvature = D.curvature := by
  apply Subtype.ext
  funext i x
  by_cases hx : x ∈ C.chart i
  · rw [(Q.transport D).curvature_apply i hx, D.curvature_apply i hx]
    have hD := (D.smooth i).contDiffAt ((C.chartOpen i).mem_nhds hx)
    have hQ := Q.contDiffAt_scalar i hx
    have h₀ := Q.nonzero i x hx
    have hγ := (contDiffAt_complexLineGaugeForm hQ h₀).differentiableAt (by simp)
    change realChernCoefficient.compContinuousAlternatingMap
      (extDeriv (fun y => D.localForm i y + complexLineGaugeForm (Q.scalar i) y) x) =
        realChernCoefficient.compContinuousAlternatingMap (extDeriv (D.localForm i) x)
    rw [extDeriv_fun_add (hD.differentiableAt (by simp)) hγ,
      extDeriv_complexLineGaugeForm_eq_zero _ (hQ.of_le (by simp)) h₀, add_zero]
  · rw [(Q.transport D).curvature.property.2.1 i x hx, D.curvature.property.2.1 i x hx]

include Q in
/-- The actual quotient Chern class depends only on the smooth line isomorphism type. -/
theorem firstChernQuotient_eq (D : OpenComplexLineConnection C L)
    (D' : OpenComplexLineConnection C M) : D.firstChernQuotient = D'.firstChernQuotient := by
  have hClass : (Q.transport D).firstChernQuotient = D.firstChernQuotient := by
    unfold OpenComplexLineConnection.firstChernQuotient
    apply congrArg (C.exactForms 2).mkQ
    exact Subtype.ext (Q.curvature_transport D)
  exact hClass.symm.trans ((Q.transport D).firstChernQuotient_eq D')

end OpenComplexLineFrameIso

end WP.Geometry.Cohomology
