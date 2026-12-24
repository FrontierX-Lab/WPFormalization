import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCircleFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeStripMass

/-! Differential of a local unit phase with the exact sign of the collision gauge. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)



open ComplexEtale Physical Physical.Weak WP.Geometry.Cohomology
variable {d : ℕ}
local notation "V" => RealModel d
variable {z f : RealModel d → ℂ} {B : RealModel d → ℝ} {x : RealModel d}

theorem read_phase_derivative {u : ℂ} (hz : ContDiffAt ℝ 1 z x)
    (hu : u ≠ 0) (h : u⁻¹ * z x ∈ Complex.slitPlane) (hB : ContDiffAt ℝ 1 B x) :
    ContDiffAt ℝ 1 (fun y => readPhase u (z y) (B y)) x ∧
    ∀ v, fderiv ℝ (fun y => readPhase u (z y) (B y)) x v =
      ((z x)⁻¹ * fderiv ℝ z x v).im / (2 * Real.pi) + fderiv ℝ B x v := by
  let g := fun y => u⁻¹ * z y
  have hc : ContDiffAt ℂ 1 Complex.log (g x) := Complex.contDiffAt_log h
  have hg : ContDiffAt ℝ 1 g x := hz.const_smul u⁻¹
  have hl := ((hc.restrict_scalars ℝ).comp x hg).add
    (contDiffAt_const (c := Complex.log u))
  have hr := Complex.imCLM.contDiff.contDiffAt.comp x hl
  refine ⟨(hr.div_const _).add hB,?_⟩
  have hd : HasFDerivAt g (u⁻¹ • fderiv ℝ z x) x :=
    (hz.differentiableAt one_ne_zero).hasFDerivAt.const_smul u⁻¹
  have hk := ((Complex.hasDerivAt_log h).hasFDerivAt.restrictScalars ℝ).comp x hd
  have hi := Complex.imCLM.hasFDerivAt.comp x (hk.add_const (Complex.log u))
  have hh := (hi.const_smul (2 * Real.pi)⁻¹).add (hB.differentiableAt one_ne_zero).hasFDerivAt
  intro v
  simp only [readPhase,div_eq_inv_mul]
  refine (DFunLike.congr_fun hh.fderiv v).trans ?_
  change (2 * Real.pi)⁻¹ * ((u⁻¹ * fderiv ℝ z x v) * (u⁻¹ * z x)⁻¹).im + _ = _
  rw [mul_inv_rev (u⁻¹) (z x),show u⁻¹ * fderiv ℝ z x v * ((z x)⁻¹ * (u⁻¹)⁻¹) =
    (u⁻¹ * (u⁻¹)⁻¹) * ((z x)⁻¹ * fderiv ℝ z x v) by ac_rfl,
    mul_inv_cancel₀ (inv_ne_zero hu),one_mul]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
