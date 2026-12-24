import Papers.WP.Proof.Geometry.ActualDomainInjectiveCell.ActualCallerCellL2
import Papers.WP.Proof.Geometry.ActualFermiWeakPullback.ActualFramedFermiWeakEnergy

/-! The original half-open physical period cell has exactly the full
complex cylinder weak energy. Angular endpoint equality is measure equality,
not deletion of a value, binder, or trace of the original function. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge

theorem actual_framed_pullback_density (A : SL(2, ℝ)) (ell : ℝ) (hell : ell ≠ 0)
    (gx gy : Plane → ℂ) (p : Plane) :
    cylinderWeakPhysicalDensity ell (framedFermiWeakGradientX A ell gx gy)
      (framedFermiWeakGradientY A ell gx gy) p =
        ell * Real.cosh p.1 * ((A • fermiPoint p.1 (ell * p.2)).im ^ 2 *
          (‖gx ((A • fermiPoint p.1 (ell * p.2)).re,
              (A • fermiPoint p.1 (ell * p.2)).im)‖ ^ 2 +
           ‖gy ((A • fermiPoint p.1 (ell * p.2)).re,
              (A • fermiPoint p.1 (ell * p.2)).im)‖ ^ 2)) := by
  let Z := fermiPoint p.1 (ell * p.2)
  have hM := actual_moebius_weak_density A⁻¹ gx gy (A • Z)
  simp only [inv_smul_smul] at hM
  have hJ : physicalFermiJacobian ell p = ell * Real.cosh p.1 * Z.im ^ 2 :=
    (div_eq_iff (pow_ne_zero 2 Z.im_ne_zero)).mp (physicalFermiJacobian_area_density ell p)
  unfold framedFermiWeakGradientX framedFermiWeakGradientY
  rw [actual_fermi_pullback_cotangent_energy ell hell, hJ]
  change ell * Real.cosh p.1 * Z.im ^ 2 *
    (‖moebiusWeakGradientX A⁻¹ gx gy (Z.re, Z.im)‖ ^ 2 +
      ‖moebiusWeakGradientY A⁻¹ gx gy (Z.re, Z.im)‖ ^ 2) = _
  rw [mul_assoc (ell * Real.cosh p.1), hM]

theorem actual_lift_open_cell_weak_energy_eq (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (c : Classes.Primitive Gamma) (delta : Gamma) (lo hi : ℝ) (gx gy : Plane → ℂ) :
    actualWeakPieceEnergy ((actualCutLiftFermiChart Gamma c delta).symm ''
      (Ioo lo hi ×ˢ Ico (0 : ℝ) 1)) gx gy =
      ∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity (Classes.length Gamma c)
        (framedFermiWeakGradientX (actualCutLiftFrame Gamma c delta) (Classes.length Gamma c) gx gy)
        (framedFermiWeakGradientY (actualCutLiftFrame Gamma c delta)
          (Classes.length Gamma c) gx gy) p)
          ∂modeCellMeasure lo hi := by
  let e := actualCutLiftFermiChart Gamma c delta
  let ell := Classes.length Gamma c
  have hell : 0 < ell := Classes.length_pos Gamma c
  unfold actualWeakPieceEnergy
  rw [← (actualCutLiftFermiChart_symm_measurePreserving Gamma c delta).setLIntegral_comp_emb
    e.symm.measurableEmbedding]
  unfold physicalFermiArea
  rw [restrict_withDensity (measurableSet_Ioo.prod measurableSet_Ico),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (by fun_prop) (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hcell : (volume : Measure Plane).restrict (Ioo lo hi ×ˢ Ico (0 : ℝ) 1) =
      modeCellMeasure lo hi := by
    unfold modeCellMeasure
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      restrict_Ico_eq_restrict_Icc]
  rw [hcell]
  apply lintegral_congr_ae
  filter_upwards with p
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (mul_nonneg hell.le (Real.cosh_pos p.1).le)]
  apply congrArg ENNReal.ofReal
  rw [actualCutLiftFermiChart_symm_frame]
  exact (actual_framed_pullback_density (actualCutLiftFrame Gamma c delta)
    ell hell.ne' gx gy p).symm

end WP.V5.Stage1.FermiCollar
