import Papers.WP.Proof.Geometry.ActualCuspEuclideanArea.ChangeArea
import Papers.WP.Proof.Geometry.ActualPositiveCuspDisk.QCoordinate
import Papers.WP.Proof.Geometry.ActualFilledCuspMeasure.Volume

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Spectral.CuspDisk Set MeasureTheory
open scoped _root_.Topology MatrixGroups ENNReal

lemma expPhysical_ne_zero (p:ℝ×ℝ):expPhysical p≠0:=expDisk_ne_zero _

/-- The ordinary real two-coordinate energy density in this local complex
chart. It is not a replacement for the existing quotient gradient owner. -/
def euclideanEnergy (f:ℂ→ℂ) (z:ℂ):ℝ:=
  ‖fderiv ℝ f z 1‖^2+‖fderiv ℝ f z Complex.I‖^2

/-- Exact conformal energy cancellation for the positive q coordinate,
proved from its actual derivative and the existing cotangent identity. -/
theorem expDisk_energy (f:ℂ→ℂ) (z:ℂ)
    (hf:DifferentiableAt ℝ f (expDisk z)):
    euclideanEnergy (f ∘ expDisk) z=
      ((2*Real.pi)^2*‖expDisk z‖^2)*euclideanEnergy f (expDisk z):=by
  have hd:=hf.hasFDerivAt.comp z (expDisk_hasFDerivAt z)
  have hr:=WP.V5.Spectral.CuspRadialEnergy.complex_cotangent_norm_rotation
    (fderiv ℝ f (expDisk z)) ((2*(Real.pi:ℂ)*Complex.I)*expDisk z)
  unfold euclideanEnergy
  rw [hd.fderiv]
  change ‖(fderiv ℝ f (expDisk z))
      (1*((2*(Real.pi:ℂ)*Complex.I)*expDisk z))‖^2+
    ‖(fderiv ℝ f (expDisk z))
      (Complex.I*((2*(Real.pi:ℂ)*Complex.I)*expDisk z))‖^2=_
  rw [one_mul,mul_comm Complex.I]
  rw [hr,Complex.normSq_eq_norm_sq,norm_mul]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,Complex.norm_I,mul_one,mul_pow]
  norm_num

/-- Full local Dirichlet integral transport on every Borel fundamental
piece. No integrability assumption or desired energy field is supplied. -/
theorem expDisk_dirichlet_lintegral {s:Set ℂ} (hs:MeasurableSet s)
    (hstrip:∀z∈s,z.re∈Ico (0:ℝ) 1) (f:ℂ→ℂ)
    (hf:∀z∈s,DifferentiableAt ℝ f (expDisk z)):
    ∫⁻w in expDisk '' s,ENNReal.ofReal (euclideanEnergy f w)=
      ∫⁻z in s,ENNReal.ofReal (euclideanEnergy (f ∘ expDisk) z):=by
  rw [expDisk_lintegral_image hs hstrip]
  apply setLIntegral_congr_fun hs
  intro z hz
  dsimp only
  rw [←ENNReal.ofReal_mul (by positivity),expDisk_energy f z (hf z hz)]

lemma expPhysical_height (p:ℝ×ℝ):diskHeight (expPhysical p)=p.2:=by
  rw [diskHeight,expPhysical_norm,Real.log_exp]
  field_simp

/-- The old explicit smooth radial factor, now on the genuine positive
holomorphic coordinate, has exactly the original physical density. -/
theorem positive_disk_metric_pullback (b:ℝ) (p:ℝ×ℝ):
    diskFactor b (expPhysical p)*((2*Real.pi)^2*‖expPhysical p‖^2)=
      (CuspDisk.density b p.2)^2:=by
  rw [diskFactor,ite_eq_right (expPhysical_ne_zero p),expPhysical_height]
  exact div_mul_cancel₀ _ (by positivity [norm_pos_iff.mpr (expPhysical_ne_zero p)])

/-- The actual local smooth metric area equals the physical cusp area
on EVERY Borel piece, before any angular averaging or integrability
assumption. This uses the real Jacobian, not a stipulated area field. -/
theorem positive_disk_metric_lintegral (b:ℝ) {s:Set (ℝ×ℝ)} (hs:MeasurableSet s)
    (hstrip:∀p∈s,p.1∈Ico (0:ℝ) 1) (g:ℂ→ℝ≥0∞):
    ∫⁻w in expPhysical '' s,ENNReal.ofReal (diskFactor b w)*g w=
      ∫⁻p in s,ENNReal.ofReal ((CuspDisk.density b p.2)^2)*g (expPhysical p):=by
  rw [expPhysical_lintegral_image hs hstrip]
  apply setLIntegral_congr_fun hs
  intro p _hp
  dsimp only
  rw [←mul_assoc,←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    mul_comm ((2*Real.pi)^2*‖expPhysical p‖^2),positive_disk_metric_pullback]

/-- SAME actual signed SL source point, SAME original q coordinate,
positive physical angle. No alternate cusp or filled surface is used. -/
theorem expPhysical_upstairs_dictionary (P:SL(2,ℝ)) (Y:ℝ) (p:ℝ×ℝ)
    (hp:0<Y+p.2):
    WP.V5.Local.ConformalWitness.CuspPuncturedDisk.upstairsCuspQ P 1
      (P • WP.V5.Spectral.CuspPhysicalArea.physicalPoint Y p)=
      (Real.exp (-2*Real.pi*Y):ℂ)*expPhysical p:=by
  rw [expPhysical_eq p.1 p.2]
  exact WP.V5.Spectral.PositiveCuspDisk.upstairs_physical_qparam P Y p.1 p.2 hp

lemma expPhysical_image_positive_strip:
    expPhysical '' {p:ℝ×ℝ|p.1∈Ico (0:ℝ) 1 ∧ 0<p.2}=
      {w:ℂ|w≠0 ∧ ‖w‖<1}:=by
  have he:expPhysical '' {p:ℝ×ℝ|p.1∈Ico (0:ℝ) 1 ∧ 0<p.2}=
      expDisk '' (Complex.measurableEquivRealProd.symm ''
        {p:ℝ×ℝ|p.1∈Ico (0:ℝ) 1 ∧ 0<p.2}):=by
    rw [image_image]
    rfl
  have hi:Complex.measurableEquivRealProd.symm ''
      {p:ℝ×ℝ|p.1∈Ico (0:ℝ) 1 ∧ 0<p.2}=
      {z:ℂ|z.re∈Ico (0:ℝ) 1 ∧ 0<z.im}:=by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact hp
    · intro hz
      exact ⟨Complex.measurableEquivRealProd z,hz,
        Complex.measurableEquivRealProd.symm_apply_apply z⟩
  rw [he,hi,expDisk_image_positive_strip]

/-- The explicit OLD cusp parameter measure is EXACTLY the smooth
positive-disk metric area under the original exponential coordinates.
No new measure or area compatibility assumption is introduced. -/
theorem original_cusp_parameter_metric_lintegral (e:ℝ) (g:ℂ→ℝ≥0∞):
    (∫⁻p,g (expPhysical p) ∂WP.V5.Spectral.FilledCuspMeasure.cuspParameterMeasure e)=
      ∫⁻w in {w:ℂ|w≠0 ∧ ‖w‖<1},
        ENNReal.ofReal (diskFactor (2*Real.sinh e) w)*g w:=by
  have hs:WP.V5.Spectral.CuspPhysicalArea.parameterStrip e
      (WP.V5.Spectral.UniformCusps.uniformHeight e)=
      {p:ℝ×ℝ|p.1∈Ico (0:ℝ) 1 ∧ 0<p.2}:=by
    ext p
    change (p.1∈Ico (0:ℝ) 1 ∧
      WP.V5.Spectral.UniformCusps.uniformHeight e<
        WP.V5.Spectral.UniformCusps.uniformHeight e+p.2)↔
          (p.1∈Ico (0:ℝ) 1 ∧ 0<p.2)
    simp only [lt_add_iff_pos_right]
  have hsm:=WP.V5.Spectral.CuspPhysicalArea.parameterStrip_measurable e
    (WP.V5.Spectral.UniformCusps.uniformHeight e)
  have hd:Measurable (fun p:ℝ×ℝ=>ENNReal.ofReal ((CuspDisk.density (2*Real.sinh e) p.2)^2)):=by
    unfold CuspDisk.density logDensity transition
    fun_prop
  unfold WP.V5.Spectral.FilledCuspMeasure.cuspParameterMeasure
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume hd _ hsm
    (Filter.Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  rw [hs,←expPhysical_image_positive_strip]
  exact (positive_disk_metric_lintegral (2*Real.sinh e) (hs ▸ hsm)
    (fun _ hp=>hp.1) g).symm

end WP.V5.Spectral.CuspEuclideanArea
