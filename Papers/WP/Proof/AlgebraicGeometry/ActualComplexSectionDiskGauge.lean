import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionOpenDisk

/-! A local Chern calculation on open subsets of a complex fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open InnerProductSpace
open WP.Geometry.Cohomology ContinuousAlternatingMap MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Radial


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℂ} {p : ℂ → E} {s : E → ℂ} {u : ℂ → ℂ}

theorem disk_gauge (ho : IsOpen U) (hp : ContDiffOn ℝ ∞ p U)
    (hs : ∀ z ∈ U, DifferentiableAt ℝ s (p z))
    (hu : ContDiffOn ℝ ∞ u U) (hn : ∀ z ∈ U, u z ≠ 0)
    (he : ∀ z ∈ U, s (p z) = z * u z)
    {z : ℂ} (hz : z ∈ U) (h0 : z ≠ 0) :
    (complexLineGaugeForm (fun y => (s y)⁻¹) (p z)).compContinuousLinearMap (fderiv ℝ p z) +
      complexLineGaugeForm u z = complexLineGaugeForm (fun w : ℂ => w⁻¹) z := by
  have hh : s (p z) ≠ 0 := by rw [he z hz]; exact mul_ne_zero h0 (hn z hz)
  have hG : s ∘ p =ᶠ[𝓝 z] (fun w => w * u w) :=
    (ho.eventually_mem hz).mono he
  have hF : complexLineGaugeForm (s ∘ p) z =
      complexLineGaugeForm (fun w => w * u w) z := by
    unfold complexLineGaugeForm
    rw [hG.fderiv_eq,hG.eq_of_nhds]
  have hd := (hp.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  have hd' := (hu.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  rw [complexLineGaugeForm_mul (fun w : ℂ => w) u differentiableAt_id hd' h0 (hn z hz)] at hF
  rw [← complexLineGaugeForm_pullback p (fun y => (s y)⁻¹) z hd ((hs z hz).inv hh)]
  change complexLineGaugeForm (fun w => ((s ∘ p) w)⁻¹) z + _ = _
  rw [inverse_gauge ((hs z hz).comp z hd) hh,hF,
    inverse_gauge (s := fun w : ℂ => w) differentiableAt_id h0]
  abel

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Radial
