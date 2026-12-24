import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNormChern

/-! Evaluate the real entry in a single geometric window on the smooth locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {g n d u v : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {k : DetFrames P}
    {i j : Index Y} {x y : Model d}

namespace NormGerm

variable (m : Hermitian.Metric (detLine R k)) (i : Index Y)
    {a : Model d → ℂ} {f : Model d → ℝ}

open FibreIntegral FibreIntegral.Relative WP.External.TopPairing

variable {z : RealModel d}
local notation "p" => OpenSmoothChartMap.onChart (changeMap R) i z

theorem curvature (hz : z ∈ (realDiagram R).chart i)
    (ha : ∀ᶠ t in 𝓝 p, AnalyticAt ℂ a t ∧ a t ≠ 0)
    (he : ∀ᶠ t in 𝓝 p, m.normSq i t = Real.exp (f t) / Complex.normSq (a t))
    (hs : ContDiffAt ℝ ∞ f p) :
    (detChern R k m).curvature.val i z =
      (extDeriv (dc (Hermitian.J d) f) p).compContinuousLinearMap
        (fderiv ℝ ((changeMap R).onChart i) z) := by
  have hp := (changeMap R).mapsChart i hz
  rw [detChern, OpenSmoothChartMap.curvature_pullbackLineConnection,
    OpenSmoothChartMap.pullbackForm_apply _ _ _ hz,
    OpenComplexLineConnection.curvature_apply _ _ hp,← exp_curvature hs]
  rw [← chern m i hp ha he]
  rfl

theorem entry (hz : z ∈ (realDiagram R).chart i)
    (ha : ∀ᶠ t in 𝓝 p, AnalyticAt ℂ a t ∧ a t ≠ 0)
    (he : ∀ᶠ t in 𝓝 p, m.normSq i t = Real.exp (f t) / Complex.normSq (a t))
    (hs : ContDiffAt ℝ ∞ f p) (H : FibreIntegral.Relative.Symbol f p) (j l : Fin (2 * d)) :
    (detChern R k m).curvature.val i z
      ![Pi.basisFun ℝ (Fin (2 * d)) j, Pi.basisFun ℝ (Fin (2 * d)) l] =
        H.integral (along R i z j) (along R i z l) := by
  rw [curvature m i hz ha he hs, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ← H.projection _ _ hs]
  unfold hessian dir
  rw [← dc_two _ hs]
  congr 1
  ext r
  fin_cases r <;> rfl

end NormGerm
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
