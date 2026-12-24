import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionGaugePower

/-! The smooth local form representing a meromorphic frame of arbitrary integral order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open InnerProductSpace
open WP.Geometry.Cohomology ContinuousAlternatingMap MeasureTheory Filter Set Metric
open scoped Real Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Radial


abbrev ComplexOne := ℂ [⋀^Fin 1]→L[ℝ] ℂ
abbrev RealOne := ℂ [⋀^Fin 1]→L[ℝ] ℝ

def normalize : ComplexOne →L[ℝ] RealOne :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ ℂ ℂ ℝ (Fin 1) realChernCoefficient

def localSection (u : ℂ → ℂ) (m : ℤ) (z : ℂ) := z ^ m * u z

def regular (R : ℝ) (m : ℤ) (u : ℂ → ℂ) (a : ℂ → ComplexOne) (z : ℂ) : RealOne :=
  normalize (a z + complexLineGaugeForm u z) + (m : ℝ) • localForm R z

variable {R : ℝ} {u : ℂ → ℂ} {m : ℤ} {a : ℂ → ComplexOne} {z : ℂ}


theorem localSection_live (hu : u z ≠ 0) (hn : m ≠ 0 → z ≠ 0) :
    localSection u m z ≠ 0 := by
  by_cases h : m = 0
  · simpa [localSection,h] using hu
  exact mul_ne_zero (zpow_ne_zero m (hn h)) hu

theorem zero_order : localSection u 0 = u := by
  funext y
  simp [localSection]

theorem zpow_diff (hz : z ≠ 0) (m : ℤ) :
    DifferentiableAt ℝ (fun w : ℂ => w ^ m) z := by
  have h : DifferentiableAt ℂ (fun w : ℂ => w) z := differentiableAt_id
  have h' : DifferentiableAt ℂ (fun w : ℂ => w ^ m) z := h.zpow (Or.inl hz)
  exact h'.restrictScalars ℝ

theorem localSection_diff (hu : DifferentiableAt ℝ u z) (hn : m ≠ 0 → z ≠ 0) :
    DifferentiableAt ℝ (localSection u m) z := by
  by_cases h : m = 0
  · rw [h,zero_order]; exact hu
  exact (zpow_diff (hn h) m).mul hu

theorem regular_outside (hR : 0 < R) (a : ℂ → ComplexOne) (hu : DifferentiableAt ℝ u z)
    (hv : u z ≠ 0) (hn : m ≠ 0 → R < ‖z‖) :
    regular R m u a z = normalize (a z + complexLineGaugeForm (localSection u m) z) := by
  by_cases hm : m = 0
  · simp [hm,zero_order,regular]
  have hz := norm_pos_iff.mp (hR.trans (hn hm))
  have hd : DifferentiableAt ℝ (fun w : ℂ => w ^ m) z :=
    zpow_diff hz m
  have he : normalize (complexLineGaugeForm (fun w : ℂ => w) z) = localForm R z :=
    angular_positive hR (hn hm)
  unfold regular localSection
  rw [complexLineGaugeForm_mul _ _ hd hu (zpow_ne_zero m hz) hv,order_gauge hz]
  simp only [map_add,map_smul,he]
  abel

theorem regular_smooth (hR : 0 < R) (m : ℤ) (ha : ContDiffAt ℝ ∞ a z)
    (hu : ContDiffAt ℝ ∞ u z) (hv : u z ≠ 0) :
    ContDiffAt ℝ ∞ (regular R m u a) z :=
  (normalize.contDiff.contDiffAt.comp z
    (ha.add (contDiffAt_complexLineGaugeForm hu hv))).add
      ((dc_smooth J ((trunc_smooth hR).comp
        (contDiff_id.norm_sq ℝ)).contDiffAt).const_smul _)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Radial
