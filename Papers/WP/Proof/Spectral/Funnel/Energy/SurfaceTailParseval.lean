import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelMassDecay

/-! Exact Parseval after integration against physical quotient area, on an
embedded Fermi half-line of the original surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory Filter
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Complete Parseval for the actual area norm on one embedded physical tail.
The function may be a graph residual, and need not be an eigenfunction. -/
theorem actual_fermi_tail_squared_norm_parseval_integrable
    (u : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (OrbitSurface.area Γ))
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (a : ℝ)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi a ×ˢ Ico (0 : ℝ) 1)))
    (hcont : Continuous (complexConjugatedFermiPullback Γ u (conjugator γ hγ)
      (translationLength (γ : SL(2, ℝ))))) :
    let s := translationLength (γ : SL(2, ℝ))
    let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
    let D (m : ℤ) (r : ℝ) := ‖Real.sqrt (s * Real.cosh r) • actualRadialCoefficient v m r‖ ^ 2
    HasSum (fun m : ℤ => ∫ r in Ioi a, D m r)
      (∫ z in (OrbitSurface.projection Γ '' ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm ''
        (Ioi a ×ˢ Ico (0 : ℝ) 1))), ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) ∧ ∀ m : ℤ, IntegrableOn (D m) (Ioi a) := by
  dsimp only
  let s := translationLength (γ : SL(2, ℝ))
  let f := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
  let D (m : ℤ) (r : ℝ) := ‖Real.sqrt (s * Real.cosh r) • actualRadialCoefficient f m r‖ ^ 2
  let W (r : ℝ) := s * Real.cosh r * ∫ θ in Ico (0 : ℝ) 1, ‖f (r,θ)‖ ^ 2
  let e := (axialFermiChart (γ : SL(2, ℝ)) hγ).symm
  have hs := translationLength_pos _ hγ
  have hP (r : ℝ) : HasSum (fun m => D m r) (W r) :=
    conjugated_angular_mass_parseval s hs f hcont r
  obtain ⟨hW, hEq⟩ := actual_Fermi_cell_square_mass_of_memLp Γ u hu γ hγ a hinj
  have hWInt : IntegrableOn W (Ioi a) := by
    have h := hW.integral_prod_left
    simp_rw [integral_const_mul] at h
    exact h
  have hWEq : (∫ r in Ioi a, W r) =
      ∫ z in (OrbitSurface.projection Γ '' (e '' (Ioi a ×ˢ Ico (0 : ℝ) 1))),
        ‖u z‖ ^ 2 ∂OrbitSurface.area Γ := by
    rw [← hEq, integral_prod _ hW]
    simp_rw [integral_const_mul]
    rfl
  have hDNonneg (m : ℤ) (r : ℝ) : 0 ≤ D m r := sq_nonneg _
  have hDCont (m : ℤ) : Continuous (D m) :=
    ((((continuous_const.mul Real.continuous_cosh).sqrt).smul
      (continuous_actualCoefficientIntegral f hcont m)).norm.pow 2)
  have hFin (F : Finset ℤ) (r : ℝ) : (∑ m ∈ F, D m r) ≤ W r :=
    (hP r).tsum_eq ▸ (hP r).summable.sum_le_tsum F (fun m _ => hDNonneg m r)
  have hDInt (m : ℤ) : IntegrableOn (D m) (Ioi a) := by
    apply hWInt.mono' (hDCont m).aestronglyMeasurable
    filter_upwards with r
    rw [Real.norm_of_nonneg (hDNonneg m r)]
    simpa only [Finset.sum_singleton] using hFin {m} r
  have hSum : Summable (fun m : ℤ => ∫ r in Ioi a, D m r) := by
    apply summable_of_sum_le (fun m => integral_nonneg (hDNonneg m))
    intro F
    rw [← integral_finsetSum F (fun m _ => hDInt m)]
    exact integral_mono (integrable_finsetSum F (fun m _ => hDInt m)) hWInt (hFin F)
  have hSumNorm : Summable (fun m : ℤ => ∫ r in Ioi a, ‖D m r‖) := by
    simp_rw [Real.norm_of_nonneg (hDNonneg _ _)]
    exact hSum
  have heq : (∑' m : ℤ, ∫ r in Ioi a, D m r) =
      ∫ z in (OrbitSurface.projection Γ '' (e '' (Ioi a ×ˢ Ico (0 : ℝ) 1))),
        ‖u z‖ ^ 2 ∂OrbitSurface.area Γ := by
    rw [integral_tsum_of_summable_integral_norm hDInt hSumNorm, ← hWEq]
    exact integral_congr_ae (Eventually.of_forall fun r => (hP r).tsum_eq)
  exact ⟨heq ▸ hSum.hasSum, hDInt⟩

theorem actual_fermi_tail_squared_norm_parseval
    (u : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (OrbitSurface.area Γ))
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (a : ℝ)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi a ×ˢ Ico (0 : ℝ) 1)))
    (hcont : Continuous (complexConjugatedFermiPullback Γ u (conjugator γ hγ)
      (translationLength (γ : SL(2, ℝ))))) :
    let s := translationLength (γ : SL(2, ℝ))
    let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
    let D (m : ℤ) (r : ℝ) := ‖Real.sqrt (s * Real.cosh r) • actualRadialCoefficient v m r‖ ^ 2
    HasSum (fun m : ℤ => ∫ r in Ioi a, D m r)
      (∫ z in (OrbitSurface.projection Γ '' ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm ''
        (Ioi a ×ˢ Ico (0 : ℝ) 1))), ‖u z‖ ^ 2 ∂OrbitSurface.area Γ) :=
  (actual_fermi_tail_squared_norm_parseval_integrable Γ u hu γ hγ a hinj hcont).1

end WP.V5.Spectral.FunnelModes
