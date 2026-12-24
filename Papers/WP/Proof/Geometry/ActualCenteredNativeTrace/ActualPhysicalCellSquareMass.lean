import Papers.WP.Proof.Geometry.ActualCenteredNativeTrace.FiniteDomainPieceMassSum

/-! Exact centered mass on the actual physical half-open period cell, with
original hyperbolic area ell*cosh(r) dr dtheta. The whole complex function is
retained; no measurability selector or area-normalization premise is used. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge

theorem actual_lift_open_cell_square_mass_eq (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (c : Classes.Primitive Gamma) (delta : Gamma) (lo hi : ℝ) (u : ℍ → ℂ) (a : ℂ) :
    (∫⁻ z in (actualCutLiftFermiChart Gamma c delta).symm ''
        (Ioo lo hi ×ˢ Ico (0 : ℝ) 1), ENNReal.ofReal (‖u z - a‖ ^ 2)) =
      ∫⁻ p, ENNReal.ofReal (Classes.length Gamma c * Real.cosh p.1 *
        ‖u ((actualCutLiftFermiChart Gamma c delta).symm p) - a‖ ^ 2)
          ∂modeCellMeasure lo hi := by
  let e := actualCutLiftFermiChart Gamma c delta
  let ell := Classes.length Gamma c
  have hell : 0 < ell := Classes.length_pos Gamma c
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
  exact (ENNReal.ofReal_mul (mul_nonneg hell.le (Real.cosh_pos p.1).le)).symm

end WP.V5.Stage1.FermiCollar
