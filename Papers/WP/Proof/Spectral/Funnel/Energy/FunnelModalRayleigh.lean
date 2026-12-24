import Papers.WP.Proof.Spectral.Funnel.Energy.ModeCutoffRayleigh
import Papers.WP.Proof.Spectral.Funnel.Energy.SurfaceRadialCutoff

/-! The actual annular modal Rayleigh correction divided by the original
cutoff mass, with the constants of (K.16). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open scoped UpperHalfPlane MatrixGroups ComplexConjugate

/-- Formula (K.16) for the computed annular spectral-expression pairing
and the true cutoff mass. Identifying the annular pairing with the complete
surface operator quadratic form requires the actual operator-domain join. -/
theorem actual_funnel_modal_rayleigh_ratio
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1 / 4 - k ^ 2) u)
    (hMass : 0 < ∫ z, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (R l C : ℝ) (hR : 0 < R) (hl : 0 < l)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ) (hBound : ∀ r, |χ r| ≤ 1)
    (hNear : ∀ r ≤ R, χ r = 1)
    (hχR : deriv χ R = 0) (hχEnd : deriv χ (R+l) = 0)
    (hGrad : ∀ r ∈ Icc R (R+l), |deriv χ r| ≤ C / l)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    let s := translationLength (γ : SL(2, ℝ))
    let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
    let b (m : ℤ) := fun x => Real.sqrt (s * Real.cosh x) • actualRadialCoefficient v m x
    let q (m : ℤ) (x : ℝ) :=
      k ^ 2 + (1 / 4 + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / s ^ 2) / Real.cosh x ^ 2
    let bc (m : ℤ) (x : ℝ) := χ x • b m x
    let E (m : ℤ) := ∫ r in R..(R+l),
      (conj (bc m r) * (-deriv (deriv (bc m)) r + q m r • bc m r)).re
    let w (z : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ z • u z
    0 < (∫ z, ‖w z‖ ^ 2 ∂OrbitSurface.area Γ) ∧
      (∑' m : ℤ, E m) / (∫ z, ‖w z‖ ^ 2 ∂OrbitSurface.area Γ) ≤
        (C / l) ^ 2 * Real.exp (-2 * k * R) / (1 - Real.exp (-2 * k * R)) := by
  dsimp only
  let d := 1 - Real.exp (-2 * k * R)
  let U := ∫ z, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ
  let w (z : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ z • u z
  let W := ∫ z, ‖w z‖ ^ 2 ∂OrbitSurface.area Γ
  have hL : d * U ≤ W :=
    (actual_funnel_cutoff_square_mass Γ u k hk hu γ hγ R hR.le χ hχ.continuous hBound hNear hinj).2
  have hd : 0 < d := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hDU : 0 < d * U := mul_pos hd hMass
  have hW : 0 < W := hDU.trans_le hL
  refine ⟨hW, ?_⟩
  have hE := (actual_cutoff_rayleigh_mode_sum Γ u k hk hu γ hγ R l C hR.le hl
    χ hχ hχR hχEnd hGrad hinj).2
  dsimp only at hE
  apply (div_le_div_of_nonneg_right hE hW.le).trans
  refine (div_le_div_of_nonneg_left (by positivity) hDU hL).trans_eq ?_
  change (C / l) ^ 2 * Real.exp (-2 * k * R) * U / (d * U) = _
  rw [mul_div_mul_right _ _ hMass.ne']

end WP.V5.Spectral.FunnelModes
