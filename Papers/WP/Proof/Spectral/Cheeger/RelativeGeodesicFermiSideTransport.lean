import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicLiftedArea
import Papers.WP.Proof.Geometry.ActualRelativeCollar.AreaDensity

/-! Actual area transport for a single period of a radial graph in an
embedded Fermi cylinder. The graph can cross the target parallel. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory WP.V5.Stage1.FermiCollar WP.V5.Spectral.CollarInflation
open WP.V5.Spectral.RelativeCollar WP.Geometry.HyperbolicModel
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.Spectral.RelativeGeodesic

/-- The sector between a lower parallel and a radial graph in an angular
fundamental interval. The half-open angular interval avoids duplication. -/
def fermiGraphSector (lower : ℝ) (radial : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Ico (0 : ℝ) 1 ∧ p.1 ∈ Icc lower (radial p.2)}

theorem measurableSet_fermiGraphSector (lower : ℝ) {radial : ℝ → ℝ}
    (h : Measurable radial) : MeasurableSet (fermiGraphSector lower radial) := by
  exact (measurable_snd measurableSet_Ico).inter
    ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (h.comp measurable_snd)))

private theorem lintegral_fermi_radial_interval (ell lower upper : ℝ)
    (hEll : 0 < ell) (h : lower ≤ upper) :
    (∫⁻ r in Icc lower upper, ENNReal.ofReal (ell * Real.cosh r)) =
      ENNReal.ofReal (ell * (Real.sinh upper - Real.sinh lower)) := by
  have hIntegrable : IntegrableOn (fun r : ℝ => ell * Real.cosh r) (Icc lower upper) :=
    (continuous_const.mul Real.continuous_cosh).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hIntegrable
    (Eventually.of_forall (fun r => mul_nonneg hEll.le (Real.cosh_pos r).le)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => Real.hasDerivAt_sinh r)
      (Real.continuous_cosh.intervalIntegrable lower upper)]

/-- Physical area of a radial subgraph, integrated using the original
Fermi density and expressed by its radial primitive. -/
theorem physicalFermiArea_fermiGraphSector (ell lower : ℝ)
    {radial : ℝ → ℝ} (hRadial : Continuous radial) (hEll : 0 < ell)
    (hLower : ∀ θ ∈ Ico (0 : ℝ) 1, lower ≤ radial θ) :
    physicalFermiArea ell (fermiGraphSector lower radial) =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..1, ell * (Real.sinh (radial θ) - Real.sinh lower)) := by
  let S := fermiGraphSector lower radial
  let f : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (ell * Real.cosh p.1)
  let F (θ : ℝ) := ell * (Real.sinh (radial θ) - Real.sinh lower)
  have hm : MeasurableSet S := measurableSet_fermiGraphSector lower hRadial.measurable
  have hf : Measurable f := by
    unfold f
    fun_prop
  unfold physicalFermiArea
  rw [withDensity_apply _ hm, ← lintegral_indicator hm]
  change (∫⁻ p, S.indicator f p ∂(volume.prod volume)) = _
  rw [lintegral_prod_symm' _ (hf.indicator hm)]
  have hs (θ : ℝ) : (∫⁻ r, S.indicator f (r, θ)) =
      (Ico (0 : ℝ) 1).indicator (fun θ => ENNReal.ofReal (F θ)) θ := by
    by_cases ht : θ ∈ Ico (0 : ℝ) 1
    · rw [indicator_of_mem ht]
      have heq : (fun r => S.indicator f (r, θ)) =
          (Icc lower (radial θ)).indicator (fun r => ENNReal.ofReal (ell * Real.cosh r)) := by
        funext r
        by_cases hr : r ∈ Icc lower (radial θ)
        · have hS : (r, θ) ∈ S := ⟨ht, hr⟩
          rw [indicator_of_mem hS, indicator_of_mem hr]
        · have hS : (r, θ) ∉ S := fun h => hr h.2
          rw [indicator_of_notMem hS, indicator_of_notMem hr]
      rw [heq, lintegral_indicator measurableSet_Icc, lintegral_fermi_radial_interval
        ell lower (radial θ) hEll (hLower θ ht)]
    · have heq : (fun r => S.indicator f (r, θ)) = fun _ => 0 := by
        funext r
        have hS : (r, θ) ∉ S := fun h => ht h.1
        exact indicator_of_notMem hS _
      rw [heq, lintegral_zero, indicator_of_notMem ht]
  simp_rw [hs]
  rw [lintegral_indicator measurableSet_Ico]
  have hcF : Continuous F := by
    unfold F
    fun_prop
  have hIntegrable : IntegrableOn F (Ico (0 : ℝ) 1) :=
    hcF.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hNonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
    exact mul_nonneg hEll.le (sub_nonneg.mpr (Real.sinh_le_sinh.mpr (hLower θ hθ)))
  rw [← ofReal_integral_eq_lintegral_ofReal hIntegrable hNonneg,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]

/-- The same area formula for the actual orbit-surface image of the
embedded sector. -/
theorem actual_area_fermiGraphSector (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (A : SL(2, ℝ)) (ell lower : ℝ)
    {radial : ℝ → ℝ} (hRadial : Continuous radial) (hEll : 0 < ell)
    (hLower : ∀ θ ∈ Ico (0 : ℝ) 1, lower ≤ radial θ)
    (hInj : InjOn (actualFermiMap Γ A ell) (fermiGraphSector lower radial)) :
    OrbitSurface.area Γ (actualFermiMap Γ A ell '' fermiGraphSector lower radial) =
      ENNReal.ofReal (∫ θ in (0 : ℝ)..1, ell * (Real.sinh (radial θ) - Real.sinh lower)) := by
  have hEq := congrArg (fun μ : Measure (OrbitSurface Γ) => μ univ)
    (actual_fermi_piece_map_eq Γ A ell hEll _
      (measurableSet_fermiGraphSector lower hRadial.measurable) hInj)
  rw [Measure.map_apply (actual_fermi_map_continuous Γ A ell).measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at hEq
  rw [← hEq, physicalFermiArea_fermiGraphSector ell lower hRadial hEll hLower]

/-- Within an embedded Fermi cylinder the area difference between a graph
side and its straightened parallel is exactly the signed trace integral,
including crossings of the parallel. -/
theorem actual_fermiGraphSector_signed_transport (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (A : SL(2, ℝ)) (c : LiftedCurve)
    (hGraph : c.longitudinal = id) (ell lower R : ℝ) (hEll : 0 < ell)
    (hLower : ∀ θ ∈ Icc (0 : ℝ) 1, lower ≤ c.radial θ) (hR : lower ≤ R)
    (hCurveInj : InjOn (actualFermiMap Γ A ell) (fermiGraphSector lower c.radial))
    (hParallelInj : InjOn (actualFermiMap Γ A ell) (fermiGraphSector lower (fun _ => R))) :
    (OrbitSurface.area Γ (actualFermiMap Γ A ell '' fermiGraphSector lower
      (fun _ => R))).toReal -
      (OrbitSurface.area Γ (actualFermiMap Γ A ell '' fermiGraphSector lower
        c.radial)).toReal =
        c.signedSweepArea (fun r => ell * Real.cosh r) R := by
  have hCont : Continuous c.radial := c.radial_smooth.continuous
  have hNonneg (radial : ℝ → ℝ)
      (hRadial : ∀ θ ∈ Icc (0 : ℝ) 1, lower ≤ radial θ) :
      0 ≤ ∫ θ in (0 : ℝ)..1, ell * (Real.sinh (radial θ) - Real.sinh lower) :=
    intervalIntegral.integral_nonneg zero_le_one fun θ hθ =>
      mul_nonneg hEll.le (sub_nonneg.mpr (Real.sinh_le_sinh.mpr (hRadial θ hθ)))
  rw [actual_area_fermiGraphSector Γ A ell lower continuous_const hEll (fun _ _ => hR)
      hParallelInj,
    actual_area_fermiGraphSector Γ A ell lower hCont hEll
      (fun θ hθ => hLower θ (Ico_subset_Icc_self hθ)) hCurveInj,
    ENNReal.toReal_ofReal (hNonneg (fun _ => R) (fun _ _ => hR)),
    ENNReal.toReal_ofReal (hNonneg c.radial hLower),
    c.signedSweepArea_eq (fermiPrimitiveCoefficient ell) _
      (fermiPrimitiveCoefficient_derivative ell) (by fun_prop) R]
  have hDisplacement : c.displacement = 1 := by simp [LiftedCurve.displacement, hGraph]
  have hDeriv : ∀ θ, deriv c.longitudinal θ = 1 := fun θ => by rw [hGraph, deriv_id]
  simp only [hDisplacement, LiftedCurve.primitiveIntegral, fermiPrimitiveCoefficient, hDeriv,
    mul_one, intervalIntegral.integral_const, sub_zero, one_smul]
  have hPrim : Continuous (fun θ => ell * Real.sinh (c.radial θ)) := by fun_prop
  have hSub (θ : ℝ) :
      ell * (Real.sinh (c.radial θ) - Real.sinh lower) =
        ell * Real.sinh (c.radial θ) - ell * Real.sinh lower := by ring
  simp_rw [hSub]
  rw [intervalIntegral.integral_sub (hPrim.intervalIntegrable 0 1)
    ((continuous_const : Continuous (fun _ : ℝ => ell * Real.sinh lower)).intervalIntegrable 0 1)]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  ring

end WP.Spectral.RelativeGeodesic
