import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeHessian

/-! A holomorphic coordinate change over the same base. Its restriction to
one fibre and the ambient differential agree on the vertical tangent space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Change (J : E →L[ℝ] E) (x : E) where
  coord : OpenPartialHomeomorph ℂ ℂ
  F : E × ℂ → E × ℂ
  fst : ∀ p, (F p).1 = p.1
  fibre : ∀ z ∈ coord.source, F (x, z) = (x, coord z)
  hol : ∀ z ∈ coord.source, DifferentiableAt ℂ coord z
  smooth : ∀ z ∈ coord.source, ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ F p
  linear : ∀ z ∈ coord.source, ∀ᶠ p in 𝓝 (x, z),
    ∀ v, fderiv ℝ F p (prodJ J v) = prodJ J (fderiv ℝ F p v)

namespace Change

variable {J : E →L[ℝ] E} {x : E} (T : Change J x) {z : ℂ}

theorem tangent (hz : z ∈ T.coord.source) (v : E × ℂ) :
    (fderiv ℝ T.F (x, z) v).1 = v.1 := by
  let L := ContinuousLinearMap.fst ℝ E ℂ
  have hd := ((T.smooth z hz).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hh := L.hasFDerivAt.comp (x, z) hd
  rw [show ⇑L ∘ T.F = ⇑L from funext T.fst] at hh
  exact congrArg (fun M : E × ℂ →L[ℝ] E => M v) (hh.unique L.hasFDerivAt)

theorem normal (hz : z ∈ T.coord.source) (w : ℂ) :
    fderiv ℝ T.F (x, z) (ver E w) = ver E (fderiv ℂ T.coord z w) := by
  let G (z : ℂ) := (x, z)
  let L := ContinuousLinearMap.inr ℝ E ℂ
  have hg (u : ℂ) : HasFDerivAt G L u := by
    simpa [G, L, ContinuousLinearMap.inr] using
      (hasFDerivAt_const (𝕜 := ℝ) x u).prodMk (hasFDerivAt_id (𝕜 := ℝ) u)
  have he : T.F ∘ G =ᶠ[𝓝 z] G ∘ T.coord := by
    filter_upwards [T.coord.open_source.mem_nhds hz] with y hy using T.fibre y hy
  have hd := ((T.smooth z hz).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hl := (hd.comp (f := G) z (hg z)).congr_of_eventuallyEq he.symm
  have hr := (hg (T.coord z)).comp z ((T.hol z hz).hasFDerivAt.restrictScalars ℝ)
  exact congrArg (fun M : ℂ →L[ℝ] E × ℂ => M w) (hl.unique hr)

end Change

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
