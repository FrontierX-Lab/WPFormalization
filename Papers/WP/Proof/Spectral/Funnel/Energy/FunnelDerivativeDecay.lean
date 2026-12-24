import Papers.WP.Proof.Spectral.Funnel.Energy.HalfLineCutoffEnergy
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelMassDecay
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelSlice

/-! All-mode cutoff derivative bound of Appendix K.3 on the original end. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open scoped UpperHalfPlane MatrixGroups

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The transformed derivative energies of all actual modes are summable,
with the uniform `l⁻² exp(-2 k (R-l))` tail of Appendix K.3. The same
physical quotient mass controls the entire sum. -/
theorem actual_funnel_halfLine_derivative_decay_of_injective_cell
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1 / 4 - k ^ 2) u) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (R l : ℝ) (hl : 0 < l) (hR : l ≤ R)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    let s := translationLength (γ : SL(2, ℝ))
    let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
    let b (m : ℤ) := fun r => Real.sqrt (s * Real.cosh r) • actualRadialCoefficient v m r
    Summable (fun m : ℤ => ∫ r in Ici R, ‖deriv (b m) r‖ ^ 2) ∧
    (∑' m : ℤ, ∫ r in Ici R, ‖deriv (b m) r‖ ^ 2) ≤
      l⁻¹ ^ 2 * Real.exp (-2 * k * (R - l)) * ∫ z, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ := by
  dsimp only
  let a := R - l
  let s := translationLength (γ : SL(2, ℝ))
  let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
  let b (m : ℤ) := fun r => Real.sqrt (s * Real.cosh r) • actualRadialCoefficient v m r
  let D (m : ℤ) := fun r => ‖b m r‖ ^ 2
  let E (m : ℤ) := ∫ r in Ici R, ‖deriv (b m) r‖ ^ 2
  let W (r : ℝ) := s * Real.cosh r * ∫ θ in Ico (0 : ℝ) 1, ‖v (r, θ)‖ ^ 2
  let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
  have ha : 0 ≤ a := sub_nonneg.mpr hR
  have hradius : a + l = R := sub_add_cancel R l
  have hinjA : InjOn (OrbitSurface.projection Γ) (e '' (Ioi a ×ˢ Ico (0 : ℝ) 1)) :=
    hinj.mono (image_mono (prod_mono (Ioi_subset_Ioi ha) (Subset.refl _)))
  have hs : 0 < s := translationLength_pos _ hγ
  have hv := actual_fermi_pullback_contDiff Γ u _ hu (conjugator γ hγ) s hs
  have hEL2 (m : ℤ) : IntegrableOn (D m) (Ioi a) ∧
      IntegrableOn (fun r => ‖deriv (b m) r‖ ^ 2) (Ioi a) :=
    (actual_eigenfunction_mode_halfLine_of_injective_cell Γ u k hk hu γ hγ m a hinjA).imp_right And.left
  have hMode (m : ℤ) : E m ≤ l⁻¹ ^ 2 * ∫ r in Ioi a, D m r := by
    let c := 1 / 4 + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / s ^ 2
    let q (r : ℝ) := k ^ 2 + c / Real.cosh r ^ 2
    have hb := conjugated_mode_contDiff_two s hs v hv m
    have hb' : Differentiable ℝ (deriv (b m)) := by
      change ContDiff ℝ 2 (b m) at hb
      rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hb
      exact hb.2.2.differentiable (by simp)
    have hqC : Continuous q :=
      continuous_const.add (continuous_const.div (Real.continuous_cosh.pow 2)
        (fun r => pow_ne_zero _ (Real.cosh_pos r).ne'))
    have hq (r : ℝ) (_ : a ≤ r) : k ^ 2 ≤ q r := by
      dsimp only [q]
      exact le_add_of_nonneg_right (by dsimp [c]; positivity)
    have hODE (r : ℝ) (_ : a ≤ r) : deriv (deriv (b m)) r = q r • b m r := by
      have h := actual_eigenfunction_mode_K13 Γ u k hu γ hγ m r
      change -deriv (deriv (b m)) r + q r • b m r = 0 at h
      rw [add_comm, ← sub_eq_add_neg] at h
      exact (sub_eq_zero.mp h).symm
    have h := halfLine_derivative_cutoff_estimate (b m) q a k l hk hl (hb.differentiable (by norm_num))
      hb' hqC hq hODE (hEL2 m).1 (hEL2 m).2
    rw [hradius] at h
    simpa only [E, integral_Ici_eq_integral_Ioi] using h
  have hWsum (r : ℝ) : HasSum (fun m => D m r) (W r) :=
    conjugated_angular_mass_parseval s hs v hv.continuous r
  have hWphys := actual_Fermi_cell_square_mass Γ u _ hu γ hγ a hinjA
  have hWint : IntegrableOn W (Ioi a) := by
    have hf := hWphys.1.integral_prod_left
    simp_rw [integral_const_mul] at hf
    exact hf
  have hWeq : (∫ r in Ioi a, W r) =
      ∫ z in (OrbitSurface.projection Γ '' (e '' (Ioi a ×ˢ Ico (0 : ℝ) 1))),
        ‖u z‖ ^ 2 ∂OrbitSurface.area Γ := by
    rw [← hWphys.2, integral_prod _ hWphys.1]
    simp_rw [integral_const_mul]
    rfl
  have hMass := actual_funnel_halfLine_mass_decay_of_injective_cell Γ u k hk hu γ hγ 0 a ha hinj
  dsimp only at hMass
  rw [zero_add, ← hWeq] at hMass
  let bound := l⁻¹ ^ 2 * Real.exp (-2 * k * a) * ∫ z, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ
  have hNonneg (m : ℤ) : 0 ≤ E m := integral_nonneg fun _ => sq_nonneg _
  have hFin (F : Finset ℤ) : ∑ m ∈ F, E m ≤ bound := by
    have hInt (m : ℤ) (_ : m ∈ F) : IntegrableOn (D m) (Ioi a) := (hEL2 m).1
    have hIntFin : IntegrableOn (fun r => ∑ m ∈ F, D m r) (Ioi a) :=
      integrable_finsetSum F hInt
    have hBound (r : ℝ) : ∑ m ∈ F, D m r ≤ W r :=
      (hWsum r).tsum_eq ▸ (hWsum r).summable.sum_le_tsum F (fun _ _ => sq_nonneg _)
    have hint := integral_mono hIntFin hWint hBound
    calc
      _ ≤ ∑ m ∈ F, l⁻¹ ^ 2 * ∫ r in Ioi a, D m r := Finset.sum_le_sum (fun m _ => hMode m)
      _ = l⁻¹ ^ 2 * ∫ r in Ioi a, ∑ m ∈ F, D m r := by
        rw [← Finset.mul_sum, integral_finsetSum F hInt]
      _ ≤ l⁻¹ ^ 2 * ∫ r in Ioi a, W r := mul_le_mul_of_nonneg_left hint (sq_nonneg _)
      _ ≤ bound := by
        dsimp only [bound]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hMass (sq_nonneg _)
  exact ⟨summable_of_sum_le hNonneg hFin, Real.tsum_le_of_sum_le hNonneg hFin⟩

end WP.V5.Spectral.FunnelModes
