import Papers.WP.Proof.Spectral.Funnel.Energy.ModeCutoffCommutator
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelDerivativeDecay

/-! Quantitative all-mode residual for the original radial cutoff. The
estimate is the squared radial Fourier form underlying (K.15). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set Filter MeasureTheory WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open scoped UpperHalfPlane MatrixGroups

/-- Summing the squared true modal residual gives the (l^{-4}) order
with the same physical tail normalization. The closed-operator norm is
obtained separately by identifying the surface residual with these modes. -/
theorem actual_funnel_modal_cutoff_residual
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ) (hk : 0 < k)
    (hu : ActualPDE.IsEigenSection Γ (1 / 4 - k ^ 2) u)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (R l C : ℝ) (hl : 0 < l) (hR : l ≤ R)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ)
    (hχ1 : ∀ r ≥ R, |deriv χ r| ≤ C * l⁻¹)
    (hχ2 : ∀ r ≥ R, |deriv (deriv χ) r| ≤ C * l⁻¹ ^ 2)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1))) :
    let s := translationLength (γ : SL(2, ℝ))
    let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
    let b (m : ℤ) := fun x => Real.sqrt (s * Real.cosh x) • actualRadialCoefficient v m x
    let q (m : ℤ) (x : ℝ) :=
      k ^ 2 + (1 / 4 + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / s ^ 2) / Real.cosh x ^ 2
    let bc (m : ℤ) (x : ℝ) := χ x • b m x
    let E (m : ℤ) := ∫ r in Ici R, ‖-deriv (deriv (bc m)) r + q m r • bc m r‖ ^ 2
    Summable E ∧ (∑' m : ℤ, E m) ≤
      10 * C ^ 2 * l⁻¹ ^ 4 * Real.exp (-2 * k * (R-l)) * ∫ z, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ := by
  dsimp only
  let s := translationLength (γ : SL(2, ℝ))
  let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
  let b (m : ℤ) := fun x => Real.sqrt (s * Real.cosh x) • actualRadialCoefficient v m x
  let q (m : ℤ) (x : ℝ) :=
    k ^ 2 + (1 / 4 + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / s ^ 2) / Real.cosh x ^ 2
  let bc (m : ℤ) (x : ℝ) := χ x • b m x
  let E (m : ℤ) := ∫ r in Ici R, ‖-deriv (deriv (bc m)) r + q m r • bc m r‖ ^ 2
  let J (m : ℤ) (r : ℝ) := -deriv (deriv χ) r • b m r - (2 * deriv χ r) • deriv (b m) r
  let D (m : ℤ) (r : ℝ) := ‖b m r‖ ^ 2
  let K (m : ℤ) (r : ℝ) := ‖deriv (b m) r‖ ^ 2
  let a := C * l⁻¹ ^ 2
  let d := C * l⁻¹
  let W (r : ℝ) := s * Real.cosh r * ∫ θ in Ico (0 : ℝ) 1, ‖v (r, θ)‖ ^ 2
  let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
  let U := ∫ z, ‖u z‖ ^ 2 ∂OrbitSurface.area Γ
  have hR0 : 0 ≤ R := hl.le.trans hR
  have hs := translationLength_pos _ hγ
  have hv := actual_fermi_pullback_contDiff Γ u _ hu (conjugator γ hγ) s hs
  have hinjR : InjOn (OrbitSurface.projection Γ) (e '' (Ioi R ×ˢ Ico (0 : ℝ) 1)) :=
    hinj.mono (image_mono (prod_mono (Ioi_subset_Ioi hR0) (Subset.refl _)))
  have hDK (m : ℤ) : IntegrableOn (D m) (Ioi R) ∧ IntegrableOn (K m) (Ioi R) :=
    (actual_eigenfunction_mode_halfLine_of_injective_cell Γ u k hk hu γ hγ m R hinjR).imp_right And.left
  have hComm (m : ℤ) : E m = ∫ r in Ioi R, ‖J m r‖ ^ 2 := by
    dsimp only [E]
    rw [integral_Ici_eq_integral_Ioi]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    exact congrArg (fun x : ℂ => ‖x‖ ^ 2) (actual_mode_cutoff_commutator Γ u k hu γ hγ χ hχ m r)
  have hχ' : ContDiff ℝ 1 (deriv χ) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hχ
    exact hχ.2.2
  have hJ (m : ℤ) : Continuous (J m) := by
    have h2 := hχ'.continuous_deriv (by simp)
    have h1 := hχ'.continuous
    have hb := conjugated_mode_contDiff_two s hs v hv m
    change ContDiff ℝ 2 (b m) at hb
    have hbC := hb.continuous
    have hb'C := hb.continuous_deriv (by norm_num)
    dsimp only [J]
    fun_prop
  have hLoc (m : ℤ) (r : ℝ) (hr : R ≤ r) : ‖J m r‖ ^ 2 ≤ 2 * a ^ 2 * D m r + 8 * d ^ 2 * K m r := by
    have hA := mul_le_mul_of_nonneg_right (hχ2 r hr) (norm_nonneg (b m r))
    have hD := mul_le_mul_of_nonneg_right (hχ1 r hr) (norm_nonneg (deriv (b m) r))
    have hT := norm_sub_le (-deriv (deriv χ) r • b m r) ((2 * deriv χ r) • deriv (b m) r)
    have hT1 : ‖(-deriv (deriv χ) r) • b m r‖ = |deriv (deriv χ) r| * ‖b m r‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg]
    have hT2 : ‖(2 * deriv χ r) • deriv (b m) r‖ =
        2 * (|deriv χ r| * ‖deriv (b m) r‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
    rw [hT1, hT2] at hT
    have hBound : ‖J m r‖ ≤ a * ‖b m r‖ + 2 * d * ‖deriv (b m) r‖ := by
      dsimp only [J]
      have he : 2 * (d * ‖deriv (b m) r‖) = 2 * d * ‖deriv (b m) r‖ := by ring
      rw [← he]
      exact hT.trans (add_le_add hA (by exact mul_le_mul_of_nonneg_left hD (by norm_num)))
    have hh := pow_le_pow_left₀ (norm_nonneg _) hBound 2
    dsimp only [D, K]
    nlinarith only [hh, sq_nonneg (a * ‖b m r‖ - 2 * d * ‖deriv (b m) r‖)]
  have hUpper (m : ℤ) : E m ≤ 2 * a ^ 2 * (∫ r in Ioi R, D m r) +
      8 * d ^ 2 * ∫ r in Ioi R, K m r := by
    rw [hComm]
    have hInt : IntegrableOn (fun r => 2 * a ^ 2 * D m r + 8 * d ^ 2 * K m r) (Ioi R) :=
      ((hDK m).1.const_mul _).add ((hDK m).2.const_mul _)
    have hjInt : IntegrableOn (fun r => ‖J m r‖ ^ 2) (Ioi R) := by
      apply hInt.mono' ((hJ m).norm.pow 2).aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := R))] with r hr
      change ‖‖J m r‖ ^ 2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hLoc m r hr.le
    have hh := integral_mono_ae hjInt hInt (by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := R))] with r hr
      exact hLoc m r hr.le)
    rw [integral_add ((hDK m).1.const_mul _) ((hDK m).2.const_mul _)] at hh
    simpa only [integral_const_mul] using hh
  have hWD := actual_Fermi_cell_square_mass Γ u _ hu γ hγ R hinjR
  have hWint : IntegrableOn W (Ioi R) := by
    have h := hWD.1.integral_prod_left
    simp_rw [integral_const_mul] at h
    exact h
  have hWeq : (∫ r in Ioi R, W r) =
      ∫ z in (OrbitSurface.projection Γ '' (e '' (Ioi R ×ˢ Ico (0 : ℝ) 1))),
        ‖u z‖ ^ 2 ∂OrbitSurface.area Γ := by
    rw [← hWD.2, integral_prod _ hWD.1]
    simp_rw [integral_const_mul]
    rfl
  have hPhi := actual_funnel_halfLine_mass_decay_of_injective_cell Γ u k hk hu γ hγ 0 R hR0 hinj
  dsimp only at hPhi
  rw [zero_add, ← hWeq] at hPhi
  have hK := actual_funnel_halfLine_derivative_decay_of_injective_cell Γ u k hk hu γ hγ R l hl hR hinj
  dsimp only at hK
  simp_rw [integral_Ici_eq_integral_Ioi] at hK
  have hNonneg (m : ℤ) : 0 ≤ E m := integral_nonneg (fun _ => sq_nonneg _)
  have hExp : Real.exp (-2 * k * R) ≤ Real.exp (-2 * k * (R-l)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  let B := 10 * C ^ 2 * l⁻¹ ^ 4 * Real.exp (-2 * k * (R-l)) * U
  have hFin (F : Finset ℤ) : ∑ m ∈ F, E m ≤ B := by
    have hm (m : ℤ) (_ : m ∈ F) : IntegrableOn (D m) (Ioi R) := (hDK m).1
    have hMassFin : (∑ m ∈ F, ∫ r in Ioi R, D m r) ≤
        Real.exp (-2 * k * (R-l)) * U := by
      rw [← integral_finsetSum F hm]
      have hPt (r : ℝ) : ∑ m ∈ F, D m r ≤ W r := by
        have h : HasSum (fun m => D m r) (W r) := conjugated_angular_mass_parseval s hs v hv.continuous r
        exact h.tsum_eq ▸ h.summable.sum_le_tsum F (fun _ _ => sq_nonneg _)
      have hInt := integral_mono (integrable_finsetSum F hm) hWint hPt
      exact hInt.trans (hPhi.trans (mul_le_mul_of_nonneg_right hExp (integral_nonneg fun _ => sq_nonneg _)))
    have hKFin : (∑ m ∈ F, ∫ r in Ioi R, K m r) ≤
        l⁻¹ ^ 2 * Real.exp (-2 * k * (R-l)) * U :=
      (hK.1.sum_le_tsum F (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))).trans hK.2
    calc
      _ ≤ ∑ m ∈ F, (2 * a ^ 2 * (∫ r in Ioi R, D m r) + 8 * d ^ 2 * ∫ r in Ioi R, K m r) :=
        Finset.sum_le_sum (fun m _ => hUpper m)
      _ ≤ 2 * a ^ 2 * (Real.exp (-2 * k * (R-l)) * U) +
          8 * d ^ 2 * (l⁻¹ ^ 2 * Real.exp (-2 * k * (R-l)) * U) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left hMassFin (by positivity))
          (mul_le_mul_of_nonneg_left hKFin (by positivity))
      _ = B := by dsimp only [a, d, B]; ring
  exact ⟨summable_of_sum_le hNonneg hFin, Real.tsum_le_of_sum_le hNonneg hFin⟩

end WP.V5.Spectral.FunnelModes
