import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathSmall
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathJet

/-! Stationary derivative of the disk weights and the varying analytic chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (P : D →L[ℂ] E) (b : ℂ → E) (f : E → ℂ)

def offset (y : D) (w : ℂ) := f (P y + b w)

def lock : D →L[ℂ] E × E × E := P.prod 0

def denominator (q : E × E × E) :=
  fderiv ℂ f q.1 q.2.1 - Complex.I * fderiv ℂ f q.1 q.2.2

theorem offset_diff {y : D} {w : ℂ} (h : AnalyticAt ℂ f (P y + b w))
    (hb : DifferentiableAt ℝ b w) :
    dz (offset P b f y) w = denominator f (lock P y + jet b w) ∧
    dbar (offset P b f y) w / dz (offset P b f y) w = quotient f (lock P y + jet b w) := by
  have he : fderiv ℝ (offset P b f y) w =
      ((fderiv ℂ f (P y + b w)).restrictScalars ℝ).comp (fderiv ℝ b w) :=
    ((h.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp w
      (hb.hasFDerivAt.const_add (P y))).fderiv
  simp [dz,dbar,denominator,quotient,he,jet,lock]

theorem denominator_cont {q : E × E × E} (h : AnalyticAt ℂ f q.1) :
    ContinuousAt (denominator f) q := by
  have ha := h.fderiv.continuousAt.comp (f := Prod.fst) (x := q) continuousAt_fst
  exact (ha.clm_apply continuousAt_snd.fst).sub
    (continuousAt_const.mul (ha.clm_apply continuousAt_snd.snd))

end WP.Analysis.PlanarRegularity.Beltrami
