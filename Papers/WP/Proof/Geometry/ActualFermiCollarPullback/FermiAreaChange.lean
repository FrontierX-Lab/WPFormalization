import Papers.WP.Proof.Geometry.ActualFermiCollarPullback.FermiPullbackEnergy
import Papers.WP.Proof.Geometry.CyclicCoordinateArea

/-! The actual area change in physical period-one Fermi coordinates, using
the genuine Euclidean derivative determinant and the existing dxdy/y² measure.
No Sobolev coordinate dictionary or trace is postulated here. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane ENNReal

namespace WP.V5.Stage1.FermiCollar

def fermiPlaneFDeriv (ell : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![(fermiRadialVector ell p).1, (fermiAngularVector ell p).1;
      (fermiRadialVector ell p).2, (fermiAngularVector ell p).2]).toContinuousLinearMap

theorem differentiable_fermiPlane (ell : ℝ) : Differentiable ℝ (fermiPlane ell) := by
  change Differentiable ℝ (fun p : ℝ × ℝ =>
    (Real.exp (ell * p.2) * Real.sinh p.1 / Real.cosh p.1,
      Real.exp (ell * p.2) / Real.cosh p.1))
  have he : Differentiable ℝ (fun p : ℝ × ℝ => Real.exp (ell * p.2)) := by fun_prop
  have hs : Differentiable ℝ (fun p : ℝ × ℝ => Real.sinh p.1) := by fun_prop
  have hc : Differentiable ℝ (fun p : ℝ × ℝ => Real.cosh p.1) := by fun_prop
  have hn (p : ℝ × ℝ) : Real.cosh p.1 ≠ 0 := ne_of_gt (Real.cosh_pos p.1)
  simpa only [fermiPlane, fermiPoint, div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using
    ((he.mul hs).mul (hc.inv hn)).prodMk (he.mul (hc.inv hn))

theorem hasFDerivAt_fermiPlane (ell : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fermiPlane ell) (fermiPlaneFDeriv ell p) p := by
  have hf := (differentiable_fermiPlane ell p).hasFDerivAt
  have hr := hf.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have ht := hf.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  have h1 : fderiv ℝ (fermiPlane ell) p (1, 0) = fermiRadialVector ell p :=
    hr.unique (fermiPlane_radial_derivative ell p.1 p.2)
  have h2 : fderiv ℝ (fermiPlane ell) p (0, 1) = fermiAngularVector ell p :=
    ht.unique (fermiPlane_angular_derivative ell p.1 p.2)
  have hm1 : fermiPlaneFDeriv ell p (1, 0) = fermiRadialVector ell p := by
    ext <;> simp [fermiPlaneFDeriv, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have hm2 : fermiPlaneFDeriv ell p (0, 1) = fermiAngularVector ell p := by
    ext <;> simp [fermiPlaneFDeriv, Matrix.toLin_finTwoProd_toContinuousLinearMap]
  have heq : fderiv ℝ (fermiPlane ell) p = fermiPlaneFDeriv ell p := by
    apply ContinuousLinearMap.ext
    intro q
    have hq : q = q.1 • (1, 0) + q.2 • (0, 1) := by ext <;> simp
    calc
      fderiv ℝ (fermiPlane ell) p q =
          q.1 • fderiv ℝ (fermiPlane ell) p (1, 0) +
            q.2 • fderiv ℝ (fermiPlane ell) p (0, 1) := by
        conv_lhs => rw [hq]
        rw [map_add, map_smul, map_smul]
      _ = q.1 • fermiPlaneFDeriv ell p (1, 0) +
          q.2 • fermiPlaneFDeriv ell p (0, 1) := by rw [h1, h2, hm1, hm2]
      _ = fermiPlaneFDeriv ell p q := by
        conv_rhs => rw [hq]
        rw [map_add, map_smul, map_smul]
  rw [← heq]
  exact hf

theorem det_fermiPlaneFDeriv (ell : ℝ) (p : ℝ × ℝ) :
    (fermiPlaneFDeriv ell p).det = physicalFermiJacobian ell p := by
  simp [fermiPlaneFDeriv, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of, physicalFermiJacobian]

theorem fermiPlane_injective (ell : ℝ) (hell : ell ≠ 0) :
    Function.Injective (fermiPlane ell) := by
  intro p q hpq
  have hz : fermiPoint p.1 (ell * p.2) = fermiPoint q.1 (ell * q.2) := by
    apply UpperHalfPlane.ext
    exact Complex.ext (congrArg Prod.fst hpq) (congrArg Prod.snd hpq)
  have hc := congrArg fermiCoordinates hz
  rw [fermiCoordinates_point, fermiCoordinates_point] at hc
  have hi := Prod.mk.inj hc
  exact Prod.ext hi.1 (mul_left_cancel₀ hell hi.2)

/-- Exact hyperbolic area of every Borel Fermi set, with physical circle period one. -/
theorem actual_volume_image_fermi (ell : ℝ) (hell : 0 < ell)
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    volume ((fun p => fermiPoint p.1 (ell * p.2)) '' s) =
      ∫⁻ p in s, ENNReal.ofReal (ell * Real.cosh p.1) := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  have he : UpperHalfPlane.coe '' ((fun p => fermiPoint p.1 (ell * p.2)) '' s) =
      Complex.measurableEquivRealProd.symm '' (fermiPlane ell '' s) := by
    rw [image_image, image_image]
    rfl
  rw [he, ← Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun p _ => (hasFDerivAt_fermiPlane ell p).hasFDerivWithinAt)
    (fermiPlane_injective ell (ne_of_gt hell)).injOn]
  apply setLIntegral_congr_fun hs
  intro p _
  have hj : 0 ≤ physicalFermiJacobian ell p := by
    rw [physicalFermiJacobian_eq]
    exact (div_pos (mul_pos hell (sq_pos_of_pos (Real.exp_pos _)))
      (Real.cosh_pos _)).le
  dsimp only
  rw [WP.Geometry.HyperbolicArea.density_eq_ofReal, det_fermiPlaneFDeriv,
    abs_of_nonneg hj, ← ENNReal.ofReal_mul hj]
  apply congrArg ENNReal.ofReal
  change physicalFermiJacobian ell p * (1 / (fermiPoint p.1 (ell * p.2)).im ^ 2) = _
  simpa only [div_eq_mul_inv, one_div, one_mul] using
    physicalFermiJacobian_area_density ell p

def physicalFermiHomeomorph (ell : ℝ) (hell : ell ≠ 0) : (ℝ × ℝ) ≃ₜ ℍ where
  toFun p := fermiPoint p.1 (ell * p.2)
  invFun z := ((fermiCoordinates z).1, (fermiCoordinates z).2 / ell)
  left_inv p := by
    change ((fermiCoordinates (fermiPoint p.1 (ell * p.2))).1,
      (fermiCoordinates (fermiPoint p.1 (ell * p.2))).2 / ell) = p
    rw [fermiCoordinates_point]
    simp [hell]
  right_inv z := by
    have he : ell * ((fermiCoordinates z).2 / ell) = (fermiCoordinates z).2 := by
      field_simp
    change fermiPoint (fermiCoordinates z).1 (ell * ((fermiCoordinates z).2 / ell)) = z
    rw [he, fermiPoint_coordinates]
  continuous_toFun :=
    fermiChart.symm.continuous.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))
  continuous_invFun := fermiChart.continuous.fst.prodMk
    (fermiChart.continuous.snd.div_const ell)

def physicalFermiArea (ell : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p => ENNReal.ofReal (ell * Real.cosh p.1))

/-- The actual global chart pushes this exact density to the existing H² volume. -/
theorem physicalFermiHomeomorph_measurePreserving (ell : ℝ) (hell : 0 < ell) :
    MeasurePreserving (physicalFermiHomeomorph ell (ne_of_gt hell))
      (physicalFermiArea ell) volume := by
  let e := physicalFermiHomeomorph ell (ne_of_gt hell)
  refine ⟨e.continuous.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply e.continuous.measurable hs]
  have hpre : MeasurableSet (e ⁻¹' s) := e.continuous.measurable hs
  change (volume.withDensity (fun p => ENNReal.ofReal (ell * Real.cosh p.1))) (e ⁻¹' s) = _
  rw [withDensity_apply _ hpre]
  have h := actual_volume_image_fermi ell hell hpre
  change volume (e '' (e ⁻¹' s)) = _ at h
  rw [Set.image_preimage_eq _ e.surjective] at h
  exact h.symm

/-- Full nonnegative-function change of variables, with no integrability field. -/
theorem actual_setLIntegral_fermi (ell : ℝ) (hell : 0 < ell)
    (f : ℍ → ℝ≥0∞) (s : Set (ℝ × ℝ)) :
    (∫⁻ p in s, f (fermiPoint p.1 (ell * p.2)) ∂physicalFermiArea ell) =
      ∫⁻ z in (fun p => fermiPoint p.1 (ell * p.2)) '' s, f z :=
  (physicalFermiHomeomorph_measurePreserving ell hell).setLIntegral_comp_emb
    (physicalFermiHomeomorph ell (ne_of_gt hell)).measurableEmbedding f s

end WP.V5.Stage1.FermiCollar
