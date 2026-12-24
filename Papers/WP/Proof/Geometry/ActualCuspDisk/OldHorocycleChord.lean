import Papers.WP.Proof.Geometry.ActualCuspDisk.BoundaryArc
import Papers.WP.Proof.Geometry.ActualCuspCutoff.NeighborhoodDisk

/-! The boundary arc has the original hyperbolic horocycle displacement.
The complex coordinates and signed parabolic frame are the actual ones. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.CuspDisk
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.FilledCapWeight

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem capRadius_lt_fillRadius : capRadius < fillRadius :=
  cuspDiskRadius_strictMono normInnerCut_pos WP.V5.Spectral.PlanarCutoffs.normInnerCut_lt_fillCut

private theorem punctured_of_norm_capRadius {z : ℂ} (hz : ‖z‖ = capRadius) :
    z ≠ 0 ∧ ‖z‖ < fillRadius := by
  exact ⟨norm_ne_zero_iff.mp (by rw [hz]; exact capRadius_positive.ne'),
    hz ▸ capRadius_lt_fillRadius⟩

/-- On the true old horocycle the old ambient hyperbolic distance is
bounded by the fixed multiple of its stock coordinate chord. -/
theorem old_cap_horocycle_dist_le_chord (c : ParabolicCuspClass Γ)
    (x y : ℂ) (hx : ‖x‖ = capRadius) (hy : ‖y‖ = capRadius) :
    dist (classDiskMap Γ fillCut fillCut_pos c ⟨x,punctured_of_norm_capRadius hx⟩)
        (classDiskMap Γ fillCut fillCut_pos c ⟨y,punctured_of_norm_capRadius hy⟩) ≤
      (Real.sinh normInnerCut / (2 * capRadius)) * ‖y - x‖ := by
  let A := cuspClassPrimitive Γ c
  let P := cuspClassFrame Γ c
  let q := cuspClassShift Γ c
  have hq : q ≠ 0 := cuspClassShift_ne_zero Γ c
  have hQ : 0 < |q| := abs_pos.mpr hq
  have hs : 0 < Real.sinh normInnerCut := Real.sinh_pos_iff.mpr normInnerCut_pos
  let H := |q| / (2 * Real.sinh normInnerCut)
  have hH : 0 < H := by dsimp [H]; positivity
  let W (θ : ℝ) : ℍ := ⟨((|q| * θ / (2 * Real.pi) : ℝ) : ℂ) +
    (H : ℂ) * Complex.I, by
      simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] using hH⟩
  let Z (θ : ℝ) := P • W θ
  have hQParam (θ : ℝ) :
      upstairsCuspQ P q (Z θ) = (capRadius : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    change Function.Periodic.qParam |q| ((P⁻¹ • (P • W θ) : ℍ) : ℂ) = _
    rw [← mul_smul, inv_mul_cancel, one_smul]
    unfold Function.Periodic.qParam
    change Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) *
      (((|q| * θ / (2 * Real.pi) : ℝ) : ℂ) + (H : ℂ) * Complex.I) / ((|q| : ℝ) : ℂ)) = _
    rw [mul_add, add_div]
    have hQ₀ : ((|q| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.ne'
    have hπ₀ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hs₀ : (Real.sinh normInnerCut : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hPhase : (2 * (Real.pi : ℂ) * Complex.I) *
        ((|q| * θ / (2 * Real.pi) : ℝ) : ℂ) / ((|q| : ℝ) : ℂ) = (θ : ℂ) * Complex.I := by
      push_cast
      field_simp [hQ₀,hπ₀]
    have hRad : (2 * (Real.pi : ℂ) * Complex.I) * ((H : ℂ) * Complex.I) / ((|q| : ℝ) : ℂ) =
        ((-Real.pi / Real.sinh normInnerCut : ℝ) : ℂ) := by
      calc
        _ = (2 * (Real.pi : ℂ) * (H : ℂ) / ((|q| : ℝ) : ℂ)) * (Complex.I * Complex.I) := by ring
        _ = _ := by
          rw [Complex.I_mul_I]
          unfold H
          push_cast
          field_simp [hQ₀,hs₀]
    rw [hPhase,hRad,Complex.exp_add,← Complex.ofReal_exp, mul_comm]
    rfl
  have hProj (w : ℂ) (hw : ‖w‖ = capRadius) (θ : ℝ) (hRead : upstairsCuspQ P q (Z θ) = w) :
      classDiskMap Γ fillCut fillCut_pos c ⟨w,punctured_of_norm_capRadius hw⟩ =
        OrbitSurface.projection Γ (Z θ) := by
    have hForm := cuspClassFrame_form Γ c
    have hCyc : OrbitSurface.projection (Subgroup.zpowers (A.val : SL(2, ℝ))) (Z θ) ∈
        cyclicCusp A.val fillCut := by
      apply (cyclicCusp_iff_disk_radius P A.val q hForm hq fillCut fillCut_pos _).mpr
      rw [parabolicDiskHomeomorph_projection, hRead, hw]
      exact capRadius_lt_fillRadius
    have hz : Z θ ∈ displacementRegion A.val fillCut :=
      (projection_mem_cyclicCusp _ _ _).mp hCyc
    let v := cyclicCuspDiskHomeomorph P A.val q hForm hq fillCut fillCut_pos
      ⟨OrbitSurface.projection (Subgroup.zpowers (A.val : SL(2, ℝ))) (Z θ),hCyc⟩
    have hv : v = (⟨w,punctured_of_norm_capRadius hw⟩ : PuncturedDisk fillRadius) :=
      Subtype.ext hRead
    change cuspDiskInclusion Γ A.val P q hForm hq fillCut fillCut_pos
      (⟨w,punctured_of_norm_capRadius hw⟩ : PuncturedDisk fillRadius) = _
    rw [← hv]
    exact cuspDiskInclusion_projection Γ A.val P q hForm hq fillCut fillCut_pos (Z θ) hz
  let δ := (y / x).arg
  have hx0 := (punctured_of_norm_capRadius hx).1
  have hxParam : upstairsCuspQ P q (Z x.arg) = x := by
    rw [hQParam, Complex.exp_mul_I, ← show (‖x‖ : ℂ) = (capRadius : ℂ) by rw [hx]]
    exact Complex.norm_mul_cos_add_sin_mul_I x
  have hPhase : Complex.exp ((δ : ℂ) * Complex.I) = y / x := by
    rw [Complex.exp_mul_I]
    have h := Complex.norm_mul_cos_add_sin_mul_I (y / x)
    rw [norm_div, hx, hy, div_self capRadius_positive.ne', Complex.ofReal_one, one_mul] at h
    exact h
  have hyParam : upstairsCuspQ P q (Z (x.arg + δ)) = y := by
    rw [hQParam, Complex.ofReal_add, add_mul, Complex.exp_add, ← mul_assoc, hPhase,
      ← hQParam, hxParam]
    rw [div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hx0, mul_one]
  have hAngle := angle_le_euclidean_chord δ (Complex.abs_arg_le_pi (y / x))
  rw [hPhase, show y / x - 1 = (y - x) / x by rw [sub_div,div_self hx0],
    norm_div,hx] at hAngle
  rw [hProj x hx x.arg hxParam, hProj y hy (x.arg + δ) hyParam]
  apply (OrbitSurface.dist_projection_le Γ _ _).trans
  change dist (P • W x.arg) (P • W (x.arg + δ)) ≤ _
  rw [(isometry_smul ℍ P).dist_eq]
  apply (UpperHalfPlane.dist_le_dist_coe_div_sqrt _ _).trans
  have hIm (θ : ℝ) : (W θ).im = H := by
    change (((|q| * θ / (2 * Real.pi) : ℝ) : ℂ) + (H : ℂ) * Complex.I).im = H
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
  have hDiff : dist (W x.arg : ℂ) (W (x.arg + δ) : ℂ) = |q| * |δ| / (2 * Real.pi) := by
    rw [dist_eq_norm]
    have he : (W x.arg : ℂ) - (W (x.arg + δ) : ℂ) =
        ((-(|q| * δ / (2 * Real.pi)) : ℝ) : ℂ) := by
      change (((|q| * x.arg / (2 * Real.pi) : ℝ) : ℂ) + (H : ℂ) * Complex.I) -
        (((|q| * (x.arg + δ) / (2 * Real.pi) : ℝ) : ℂ) + (H : ℂ) * Complex.I) = _
      push_cast
      ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
      abs_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  rw [hIm,hIm,Real.sqrt_mul_self hH.le,hDiff]
  have hRate : (|q| * |δ| / (2 * Real.pi)) / H =
      (Real.sinh normInnerCut / Real.pi) * |δ| := by
    dsimp [H]
    field_simp [hQ.ne', hs.ne', Real.pi_pos.ne']
  rw [hRate]
  calc
    _ ≤ (Real.sinh normInnerCut / Real.pi) *
        (Real.pi / 2 * (‖y - x‖ / capRadius)) :=
      mul_le_mul_of_nonneg_left hAngle (div_nonneg hs.le Real.pi_pos.le)
    _ = _ := by field_simp [capRadius_positive.ne',Real.pi_pos.ne']

end WP.V5.Spectral.CuspDisk
