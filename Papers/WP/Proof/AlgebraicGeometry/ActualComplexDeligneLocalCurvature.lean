import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLocalMetric

/-! The corrected and glued determinant metric has the desired curvature on
every window, including windows whose centres differ from the evaluation point. -/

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

namespace Localized

variable {W : Windows k} (T : Localized W)

theorem gauge (hx : x ∈ (P i).coordinates.domain)
    (hy : y ∈ (W.patch i x hx).domain) :
    Hermitian.form (fun z => Real.exp (T.value i x hx z)) y =
      Hermitian.form (T.normSq i) y + complexLineGaugeForm (W.patch i x hx).coeff y := by
  have hd := (W.patch i x hx).inside hy
  have h := Hermitian.change (h := fun z => Real.exp (T.value i x hx z)) (k := T.normSq i)
    (f := id) differentiableAt_id ((W.patch i x hx).analytic y hy).differentiableAt
    ((W.patch i x hx).nonzero hy) ((T.smoothAt hd).differentiableAt (by simp)) (T.pos hd) (by
      filter_upwards [(W.patch i x hx).isOpen.mem_nhds hy] with z hz
      rw [id_eq, T.eq_on hx hz]
      exact (mul_div_cancel₀ _ (Complex.normSq_pos.mpr ((W.patch i x hx).nonzero hz)).ne').symm)
  rw [h, fderiv_id]
  rfl

theorem chart (hx : x ∈ (P i).coordinates.domain)
    (hy : y ∈ (W.patch i x hx).domain) :
    realLineChernForm (Hermitian.form (T.normSq i)) y =
      realLineChernForm (Hermitian.form (fun z => Real.exp (T.value i x hx z))) y := by
  have he : Hermitian.form (fun z => Real.exp (T.value i x hx z)) =ᶠ[𝓝 y] fun z =>
      Hermitian.form (T.normSq i) z + complexLineGaugeForm (W.patch i x hx).coeff z := by
    filter_upwards [(W.patch i x hx).isOpen.mem_nhds hy] with z hz
    exact T.gauge hx hz
  have hd := (W.patch i x hx).inside hy
  have hs := Hermitian.smooth (T.smoothAt hd) (T.pos hd)
  have hg : ContDiffAt ℝ ∞ (W.patch i x hx).coeff y :=
    (((W.patch i x hx).analytic _ hy).restrictScalars (𝕜 := ℝ)).contDiffAt
  have h₀ := (W.patch i x hx).nonzero hy
  have hγ := (contDiffAt_complexLineGaugeForm hg h₀).differentiableAt (by simp)
  unfold realLineChernForm
  rw [he.extDeriv_eq, extDeriv_fun_add (hs.differentiableAt (by simp)) hγ,
    extDeriv_complexLineGaugeForm_eq_zero _ (hg.of_le (by simp)) h₀, add_zero]

variable (R : P.Pairs)

def connection := detChern R k (T.metric R)

theorem curvature {z} (hz : z ∈ (realDiagram R).chart i)
    (hx : x ∈ (P ((changeMap R).onIndex i)).coordinates.domain)
    (hy : (changeMap R).onChart i z ∈ (W.patch _ x hx).domain) :
    (T.connection R).curvature.val i z =
      (extDeriv (dc (Hermitian.J d) (T.value _ x hx))
        ((changeMap R).onChart i z)).compContinuousLinearMap
          (fderiv ℝ ((changeMap R).onChart i) z) := by
  have hp := (changeMap R).mapsChart i hz
  have hs := (T.smooth _ x hx).contDiffAt ((W.patch _ _ hx).isOpen.mem_nhds hy)
  rw [connection, detChern, OpenSmoothChartMap.curvature_pullbackLineConnection,
    OpenSmoothChartMap.pullbackForm_apply _ _ _ hz,
    OpenComplexLineConnection.curvature_apply _ _ hp, ← exp_curvature hs]
  rw [← T.chart hx hy]
  rfl

end Localized

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
