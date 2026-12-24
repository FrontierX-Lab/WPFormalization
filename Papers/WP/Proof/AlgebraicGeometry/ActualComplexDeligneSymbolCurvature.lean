import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSymbolMetric

/-! The curvature of the logarithmic determinant in finite-divisor symbols. -/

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

variable {C : Charts k u v} (W : Weights C) (R : P.Pairs)

theorem Weights.gauge (hx : x ∈ (diagram R).chart i) :
    Hermitian.form (W.norm i) x = Hermitian.form ((W.metric R).normSq i) x +
      complexLineGaugeForm (C.coeff i) x := by
  have hs := ((W.metric R).smooth i).contDiffAt (((diagram R).chartOpen i).mem_nhds hx)
  have h := Hermitian.change (h := W.norm i) (k := (W.metric R).normSq i)
    (f := id) differentiableAt_id (C.analytic i x hx).differentiableAt (C.nonzero hx)
    (hs.differentiableAt (by simp)) ((W.metric R).positive i x hx) (by
      filter_upwards [((diagram R).chartOpen i).mem_nhds hx] with z hz
      exact (mul_div_cancel₀ (W.norm i z) (Complex.normSq_pos.mpr (C.nonzero hz)).ne').symm)
  rw [h, fderiv_id]
  rfl

theorem Weights.chart (hx : x ∈ (diagram R).chart i) :
    realLineChernForm ((Hermitian.form) ((W.metric R).normSq i)) x =
      realLineChernForm (Hermitian.form (W.norm i)) x := by
  have he : Hermitian.form (W.norm i) =ᶠ[𝓝 x] fun y =>
      Hermitian.form ((W.metric R).normSq i) y + complexLineGaugeForm (C.coeff i) y := by
    filter_upwards [((diagram R).chartOpen i).mem_nhds hx] with z hz
    exact W.gauge R hz
  have hm := ((W.metric R).smooth i).contDiffAt (((diagram R).chartOpen i).mem_nhds hx)
  have hs := Hermitian.smooth hm ((W.metric R).positive _ _ hx)
  have hg : ContDiffAt ℝ ∞ (C.coeff i) x :=
    ((C.analytic i x hx).restrictScalars (𝕜 := ℝ)).contDiffAt
  have h₀ := C.nonzero hx
  have hγ := (contDiffAt_complexLineGaugeForm hg h₀).differentiableAt (by simp)
  unfold realLineChernForm
  rw [he.extDeriv_eq, extDeriv_fun_add (hs.differentiableAt (by simp)) hγ,
    extDeriv_complexLineGaugeForm_eq_zero _ (hg.of_le (by simp)) h₀, add_zero]

/-- The true determinant curvature on an oriented real chart only sees the symbol norm.
The auxiliary quotient and the holomorphic correction contribute no curvature. -/
theorem Weights.curvature {z} (hz : z ∈ (realDiagram R).chart i) :
    (detChern R k (W.metric R)).curvature.val i z =
      (realLineChernForm (Hermitian.form (W.norm ((changeMap R).onIndex i)))
        ((changeMap R).onChart i z)).compContinuousLinearMap
          (fderiv ℝ ((changeMap R).onChart i) z) := by
  have hx := (changeMap R).mapsChart i hz
  rw [detChern, OpenSmoothChartMap.curvature_pullbackLineConnection,
    OpenSmoothChartMap.pullbackForm_apply _ _ _ hz,
    OpenComplexLineConnection.curvature_apply _ _ hx, ← W.chart R hx]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
