import Papers.WP.Proof.Geometry.ActualCutCollarSide.ActualSimpleCollarAxisAvoidance

/-! Genuine closed physical radial bands, including negative radius. The
same period-one cell and actual embedded quotient area are retained. -/

noncomputable section

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCollar WP.External.ShortLoopStraighteningGeometry

theorem physical_closed_radial_cell_area (ell lo hi : ℝ) (hell : 0 < ell) (hlo : lo ≤ hi) :
    physicalFermiArea ell (Icc lo hi ×ˢ Ico (0 : ℝ) 1) =
      ENNReal.ofReal (ell * (Real.sinh hi - Real.sinh lo)) := by
  unfold physicalFermiArea
  rw [withDensity_apply _ (measurableSet_Icc.prod measurableSet_Ico)]
  change (∫⁻ p in Icc lo hi ×ˢ Ico (0 : ℝ) 1,
    ENNReal.ofReal (ell * Real.cosh p.1) ∂(volume.prod volume)) = _
  rw [setLIntegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico,
    sub_zero, ENNReal.ofReal_one, mul_one]
  have hint : IntegrableOn (fun r : ℝ => ell * Real.cosh r) (Icc lo hi) :=
    (continuous_const.mul Real.continuous_cosh).integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun r => mul_nonneg hell.le (Real.cosh_pos r).le))]
  apply congrArg ENNReal.ofReal
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlo,
    intervalIntegral.integral_const_mul]
  exact congrArg (fun x => ell * x) (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := lo) (b := hi) (fun r _ => Real.hasDerivAt_sinh r)
    (Real.continuous_cosh.intervalIntegrable lo hi))

theorem actual_closed_radial_cell_volume (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (lo hi : ℝ) (hlo : lo ≤ hi) :
    volume ((axialFermiChart A hA).symm '' (Icc lo hi ×ˢ Ico (0 : ℝ) 1)) =
      ENNReal.ofReal (translationLength A * (Real.sinh hi - Real.sinh lo)) := by
  let e := (axialFermiChart A hA).symm
  have hm := (axialFermiChart_symm_measurePreserving A hA).measure_preimage_emb
    e.measurableEmbedding (e '' (Icc lo hi ×ˢ Ico (0 : ℝ) 1))
  rw [preimage_image_eq _ e.injective] at hm
  exact hm.symm.trans (physical_closed_radial_cell_area _ lo hi (translationLength_pos A hA) hlo)

theorem actual_simple_closed_radial_cell_area (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (f : ClosedLoop (OrbitSurface Gamma)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Gamma (F t) = f.map t)
    (gamma : Gamma) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|) (lo hi : ℝ) (hlo : lo ≤ hi)
    (hwidth : ∀ r ∈ Icc lo hi, |r| <
      Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) :
    OrbitSurface.area Gamma (OrbitSurface.projection Gamma ''
      ((axialFermiChart gamma hgamma).symm '' (Icc lo hi ×ˢ Ico (0 : ℝ) 1))) =
      ENNReal.ofReal (translationLength gamma * (Real.sinh hi - Real.sinh lo)) := by
  let _cyclicDiscrete : DiscreteTopology (Subgroup.zpowers (gamma : SL(2, ℝ))) :=
    cyclic_discreteTopology gamma hgamma
  let _cyclicFree : IsCancelSMul (Subgroup.zpowers (gamma : SL(2, ℝ))) ℍ :=
    cyclic_isCancelSMul gamma hgamma
  let H := (axialFermiChart gamma hgamma).symm '' (Icc lo hi ×ˢ Ico (0 : ℝ) 1)
  have hi0 := simple_lift_cyclicInclusion_injOn Gamma f hf F hF gamma hend hgamma
  have ht : OrbitSurface.projection (Subgroup.zpowers (gamma : SL(2, ℝ))) '' H ⊆
      cyclicTube gamma hgamma (Real.arsinh (1 / Real.sinh (translationLength gamma / 2))) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    change infDist _ _ < _
    rw [actual_cyclic_distance_Fermi, Homeomorph.apply_symm_apply]
    exact hwidth p.1 hp.1
  have hsub : H ⊆ axialFermiPeriodCell gamma hgamma (lo - 1) (hi + 1) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩, rfl⟩
  have hinj : InjOn (OrbitSurface.projection Gamma) H := by
    intro x hx y hy heq
    have he := hi0 (ht ⟨x, hx, rfl⟩) (ht ⟨y, hy, rfl⟩) heq
    exact axialFermiPeriodCell_projection_injective gamma hgamma (lo - 1) (hi + 1)
      (hsub hx) (hsub hy) he
  have hm : MeasurableSet H := (axialFermiChart gamma hgamma).symm.measurableEmbedding
    |>.measurableSet_image.mpr (measurableSet_Icc.prod measurableSet_Ico)
  rw [OrbitSurface.area_image Gamma hm hinj]
  exact actual_closed_radial_cell_volume gamma hgamma lo hi hlo

end WP.V5.Stage1.FermiCollar
