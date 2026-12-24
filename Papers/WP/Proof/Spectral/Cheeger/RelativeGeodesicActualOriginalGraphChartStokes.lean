import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalFluxLinearChart
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicWeightedOriginalSideCases
import Mathlib.MeasureTheory.Function.Jacobian

/-! Change of variables from the original log-height plane to a
positively oriented graph chart, including its exact weight remainder. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Function MeasureTheory Set

namespace WP.Spectral.RelativeGeodesic

private theorem det_positive_chart_mul_inverse_det
    (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) :
    e.toContinuousLinearMap.det * e.symm.toContinuousLinearMap.det = 1 := by
  have h := LinearMap.det_comp e.toLinearEquiv.toLinearMap e.symm.toLinearEquiv.toLinearMap
  have he : e.toLinearEquiv.toLinearMap.comp e.symm.toLinearEquiv.toLinearMap =
      LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact e.apply_symm_apply x
  rw [he,LinearMap.det_id] at h
  exact h.symm

private theorem integral_positive_coordinate_image
    (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (hE : 0 < e.toContinuousLinearMap.det)
    (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (F G : ℝ × ℝ → ℝ)
    (h : ∀ p ∈ S, F (e p) = e.symm.toContinuousLinearMap.det * G p) :
    (∫ q in e '' S, F q) = ∫ p in S, G p := by
  change (∫ q in e.toContinuousLinearMap '' S, F q) = ∫ p in S, G p
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun p _ => e.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt) e.injective.injOn]
  apply setIntegral_congr_fun hS
  intro p hp
  change |e.toContinuousLinearMap.det| * F (e p) = G p
  rw [abs_of_pos hE,h p hp,← mul_assoc,det_positive_chart_mul_inverse_det,one_mul]

private theorem outside_support_original_weight_differential_zero
    {S : Set (ℝ × ℝ)} {W : ℝ × ℝ → ℝ} (hS : tsupport W ⊆ S)
    {p : ℝ × ℝ} (hp : p ∉ S) : W p = 0 ∧ fderiv ℝ W p = 0 := by
  have hw : p ∉ tsupport W := fun h => hp (hS h)
  exact ⟨notMem_support.mp (fun h => hw (subset_tsupport W h)),
    notMem_support.mp (fun h => hw (support_fderiv_subset ℝ h))⟩

/-- On a weighted actual graph chart, the original physical density
difference equals its signed graph boundary flux and the unchanged
weight-derivative remainder in the original log-height coordinates. -/
theorem original_weighted_area_change_in_positive_graph_chart
    (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (he : 0 < e.toContinuousLinearMap.det)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g) (above : Bool)
    (S D : Set (ℝ × ℝ)) (hSD : MeasurableSet (S ∩ D))
    (hSide : ∀ p ∈ S, p ∈ D ↔ if above then g (e p).1 < (e p).2 else (e p).2 < g (e p).1)
    (W : ℝ × ℝ → ℝ) (hW : ContDiff ℝ 1 W) (hWC : HasCompactSupport W)
    (hWS : tsupport W ⊆ S)
    (x y : ℝ × (ℝ × ℝ) → ℝ) (hx : ContDiff ℝ 2 x) (hy : ContDiff ℝ 2 y)
    (hPos : ∀ p, y p ≠ 0) :
    let T (q : ℝ × (ℝ × ℝ)) := (q.1,e.symm q.2)
    let A₀ := integratedPoincareFlux x y (1,0)
    let B₀ := integratedPoincareFlux x y (0,1)
    let J := poincarePullbackDensity x y (0,(1,0)) (0,(0,1))
    let A := integratedPoincareFlux (x ∘ T) (y ∘ T) (1,0)
    let B := integratedPoincareFlux (x ∘ T) (y ∘ T) (0,1)
    (∫ p in S ∩ D, W p * (J (1,p) - J (0,p))) =
      (if above then 1 else -1 : ℝ) *
        (∫ t : ℝ, W (e.symm (t,g t)) * (A (t,g t) + deriv g t * B (t,g t))) -
          ∫ p in S ∩ D, (fderiv ℝ W p (1,0) * B₀ p - fderiv ℝ W p (0,1) * A₀ p) := by
  let T (q : ℝ × (ℝ × ℝ)) := (q.1,e.symm q.2)
  let X := x ∘ T
  let Y := y ∘ T
  let A₀ := integratedPoincareFlux x y (1,0)
  let B₀ := integratedPoincareFlux x y (0,1)
  let A := integratedPoincareFlux X Y (1,0)
  let B := integratedPoincareFlux X Y (0,1)
  let J := poincarePullbackDensity x y (0,(1,0)) (0,(0,1))
  let J' := poincarePullbackDensity X Y (0,(1,0)) (0,(0,1))
  let W' := W ∘ e.symm
  let F (p : ℝ × ℝ) := W p * (J (1,p) - J (0,p))
  let F' (p : ℝ × ℝ) := W' p * (J' (1,p) - J' (0,p))
  let R (p : ℝ × ℝ) := fderiv ℝ W p (1,0) * B₀ p - fderiv ℝ W p (0,1) * A₀ p
  let R' (p : ℝ × ℝ) := fderiv ℝ W' p (1,0) * B p - fderiv ℝ W' p (0,1) * A p
  let H := if above then {p : ℝ × ℝ | g p.1 < p.2} else {p : ℝ × ℝ | p.2 < g p.1}
  have hT : ContDiff ℝ 2 T := contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)
  have hX : ContDiff ℝ 2 X := hx.comp hT
  have hY : ContDiff ℝ 2 Y := hy.comp hT
  have hYW (p : ℝ × (ℝ × ℝ)) : Y p ≠ 0 := hPos (T p)
  have hW' : ContDiff ℝ 1 W' := hW.comp e.symm.contDiff
  have hW'C : HasCompactSupport W' := hWC.comp_homeomorph e.symm.toHomeomorph
  have hW'S : tsupport W' ⊆ e '' S := by
    have h := hWS
    refine (closure_minimal ?_ (e.toHomeomorph.isClosedMap _ (isClosed_tsupport W))).trans (image_mono h)
    intro p hp
    refine ⟨e.symm p,subset_tsupport W (show W (e.symm p) ≠ 0 from hp),e.apply_symm_apply p⟩
  have hHP (p : ℝ × ℝ) (hp : p ∈ S) : e p ∈ H ↔ p ∈ D := by
    cases above <;> simpa [H] using (hSide p hp).symm
  have hInc : e '' (S ∩ D) ⊆ H := by
    rintro _ ⟨p,⟨hpS,hpD⟩,rfl⟩
    exact (hHP p hpS).mpr hpD
  have hHo : IsOpen H := by
    cases above
    · exact isOpen_lt continuous_snd (hg.continuous.comp continuous_fst)
    · exact isOpen_lt (hg.continuous.comp continuous_fst) continuous_snd
  have hOff (p : ℝ × ℝ) (hp : p ∈ H \ e '' (S ∩ D)) : p ∉ e '' S := by
    rintro ⟨q,hq,rfl⟩
    exact hp.2 ⟨q,⟨hq,(hHP q hq).mp hp.1⟩,rfl⟩
  have hF'r : (∫ p in H, F' p) = ∫ p in e '' (S ∩ D), F' p :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hHo.measurableSet hInc
      (fun p hp => by
        change W' p * _ = 0
        rw [(outside_support_original_weight_differential_zero hW'S (hOff p hp)).1,zero_mul])
  have hR'r : (∫ p in H, R' p) = ∫ p in e '' (S ∩ D), R' p :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hHo.measurableSet hInc (fun p hp => by
      change fderiv ℝ W' p (1,0) * _ - fderiv ℝ W' p (0,1) * _ = 0
      simp only [(outside_support_original_weight_differential_zero hW'S (hOff p hp)).2,
        zero_apply,zero_mul,sub_self])
  have hJ (t : ℝ) (p : ℝ × ℝ) : J' (t,e p) = e.symm.toContinuousLinearMap.det * J (t,p) := by
    have h := poincare_spatial_density_linear_chart e.symm.toContinuousLinearMap x y
      (hx.differentiable (by norm_num)) (hy.differentiable (by norm_num)) t (e p)
    change J' (t,e p) = _ * J (t,e.symm (e p)) at h
    rwa [e.symm_apply_apply] at h
  have hFD (p : ℝ × ℝ) : F' (e p) = e.symm.toContinuousLinearMap.det * F p := by
    change W (e.symm (e p)) * (J' (1,e p) - J' (0,e p)) = _
    rw [e.symm_apply_apply,hJ,hJ]
    dsimp only [F]
    ring
  have hRD (p : ℝ × ℝ) : R' (e p) = e.symm.toContinuousLinearMap.det * R p := by
    have h := weighted_poincare_flux_remainder_linear_chart e.symm.toContinuousLinearMap W
      (hW.differentiable one_ne_zero) x y (hx.of_le (by norm_num)) (hy.of_le (by norm_num)) hPos (e p)
    change R' (e p) = _ * R (e.symm (e p)) at h
    rwa [e.symm_apply_apply] at h
  have hFI := integral_positive_coordinate_image e he (S ∩ D) hSD F' F (fun p _ => hFD p)
  have hRI := integral_positive_coordinate_image e he (S ∩ D) hSD R' R (fun p _ => hRD p)
  obtain ⟨hFlux,hJ'⟩ := integrated_poincare_flux_area_change X Y hX hY hYW
  have hWhole :
      (∫ p in H, F' p) =
        (if above then 1 else -1 : ℝ) * (∫ t : ℝ, W' (t,g t) * (A (t,g t) + deriv g t * B (t,g t))) -
          ∫ p in H, R' p := by
    have hDens (p : ℝ × ℝ) :
        F' p = W' p * (fderiv ℝ B p (1,0) - fderiv ℝ A p (0,1)) :=
      congrArg (fun z => W' p * z) (hJ' p)
    simp_rw [hDens]
    cases above
    · simpa only [H,Bool.false_eq_true,ite_false,neg_one_mul,R'] using
        oriented_lower_graph_side_weighted_stokes g hg A B W' (hFlux _) (hFlux _) hW' hW'C
    · simpa only [H,ite_true,one_mul,R'] using
        oriented_upper_graph_side_weighted_stokes g hg A B W' (hFlux _) (hFlux _) hW' hW'C
  rw [hF'r,hR'r,hFI,hRI] at hWhole
  exact hWhole

end WP.Spectral.RelativeGeodesic
