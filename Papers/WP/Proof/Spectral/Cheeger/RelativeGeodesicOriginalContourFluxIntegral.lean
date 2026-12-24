import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFluxWeightRemainder
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicAmbientFluxEndpointSweep
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Integrals of the ambient one-form in the written contour parameter
are periodic and independent of the coherent choice of original lift. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Filter Function MeasureTheory Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
  {n : ℕ} {f : Fin n → ClosedLoop (Space Γ C)} {motion : ℕ → CompactCutIsotopy Γ C}

/-- The ambient flux read on a written original lifted contour and
tested against a genuine quotient weight. -/
def weightedOriginalContourFlux (L : C(ℝ × (ℝ × ℝ),ℍ)) (q : ℝ → ℍ)
    (w : OrbitSurface Γ → ℝ) (t : ℝ) : ℝ :=
  let a (s : ℝ) := originalLogHeightChart (q s)
  w (OrbitSurface.projection Γ (q t)) *
    integratedPoincareFlux (fun p => (L p).re) (fun p => (L p).im) (deriv a t) (a t)

private theorem actual_flux_tangent_coordinate_readout
    (L : C(ℝ × (ℝ × ℝ),ℍ)) (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (p v : ℝ × ℝ) :
    let x (z : ℝ × (ℝ × ℝ)) := (L z).re
    let y (z : ℝ × (ℝ × ℝ)) := (L z).im
    integratedPoincareFlux x y v p =
      v.1 * integratedPoincareFlux x y (1,0) p + v.2 * integratedPoincareFlux x y (0,1) p := by
  let x (z : ℝ × (ℝ × ℝ)) := (L z).re
  let y (z : ℝ × (ℝ × ℝ)) := (L z).im
  have hx : ContDiff ℝ 1 x := (Complex.reCLM.contDiff.comp hL).of_le (by simp)
  have hy : ContDiff ℝ 1 y := (Complex.imCLM.contDiff.comp hL).of_le (by simp)
  obtain ⟨β,hβ⟩ := integrated_poincare_flux_is_continuous_linear x y hx hy (fun z => (L z).im_ne_zero) p
  change integratedPoincareFlux x y v p =
    v.1 * integratedPoincareFlux x y (1,0) p + v.2 * integratedPoincareFlux x y (0,1) p
  simp_rw [← hβ]
  calc
    β v = β (v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ)) := by congr 1; ext <;> simp
    _ = _ := by simp only [map_add,map_smul,smul_eq_mul]

/-- The actual test integral in the original parameter has a continuous
integrand, including at the written seam in a coherent lift. -/
theorem continuous_weightedOriginalContourFlux
    (L : C(ℝ × (ℝ × ℝ),ℍ)) (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun s => (q s : ℂ)))
    (w : OrbitSurface Γ → ℝ) (hw : Continuous w) :
    Continuous (weightedOriginalContourFlux L q w) := by
  let a (s : ℝ) := originalLogHeightChart (q s)
  let x (z : ℝ × (ℝ × ℝ)) := (L z).re
  let y (z : ℝ × (ℝ × ℝ)) := (L z).im
  have ha := contDiff_originalLogHeightChart_comp q hq
  have hcQ : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  have hcW := hw.comp ((OrbitSurface.continuous_projection Γ).comp hcQ)
  have hx : ContDiff ℝ 2 x := (Complex.reCLM.contDiff.comp hL).of_le (by simp)
  have hy : ContDiff ℝ 2 y := (Complex.imCLM.contDiff.comp hL).of_le (by simp)
  obtain ⟨hF,_⟩ := integrated_poincare_flux_area_change x y hx hy (fun z => (L z).im_ne_zero)
  have hD : Continuous (deriv a) := (ha.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuous_deriv_one
  have he : weightedOriginalContourFlux L q w =
      fun t => w (OrbitSurface.projection Γ (q t)) *
        ((deriv a t).1 * integratedPoincareFlux x y (1,0) (a t) +
          (deriv a t).2 * integratedPoincareFlux x y (0,1) (a t)) := by
    funext t
    exact congrArg (fun z => w (OrbitSurface.projection Γ (q t)) * z)
      (actual_flux_tangent_coordinate_readout L hL (a t) (deriv a t))
  rw [he]
  exact hcW.mul (((continuous_fst.comp hD).mul ((hF (1,0)).continuous.comp ha.continuous)).add
    ((continuous_snd.comp hD).mul ((hF (0,1)).continuous.comp ha.continuous)))

/-- Actual deck compatibility makes the common written flux
periodic across the original contour seam. -/
theorem weightedOriginalContourFlux_periodic
    (L : C(ℝ × (ℝ × ℝ),ℍ)) (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (hDeck : ∀ (a : Γ) t z, L (t,originalLogHeightChart (a • z)) =
      a • L (t,originalLogHeightChart z))
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun s => (q s : ℂ))) (δ : Γ)
    (hPeriod : ∀ t, q (t+1) = δ • q t) (w : OrbitSurface Γ → ℝ) :
    Periodic (weightedOriginalContourFlux L q w) 1 := by
  let a (s : ℝ) := originalLogHeightChart (q s)
  let M := originalLogHeightFrame (δ : SL(2, ℝ))
  have ha := contDiff_originalLogHeightChart_comp q hq
  have hM := contDiff_originalLogHeightFrame (δ : SL(2, ℝ))
  have haPer (t : ℝ) : a (t+1) = M (a t) := by
    change originalLogHeightChart (q (t+1)) =
      originalLogHeightChart ((δ : SL(2, ℝ)) • originalLogHeightChart.symm (originalLogHeightChart (q t)))
    rw [originalLogHeightChart.symm_apply_apply,hPeriod]
    rfl
  have haD (t : ℝ) : deriv a (t+1) = fderiv ℝ M (a t) (deriv a t) := by
    have hShift : HasDerivAt (fun s : ℝ => s+1) 1 t := by
      simpa only [id_eq] using (hasDerivAt_id t).add_const (1 : ℝ)
    have h1 : HasDerivAt (fun s : ℝ => a (s+1)) (deriv a (t+1)) t := by
      have ha' : DifferentiableAt ℝ a (t+1) := ha.differentiable (by simp) (t+1)
      exact ha'.hasFDerivAt.comp_hasDerivAt t hShift
    have h2 := ((hM.differentiable (by simp) (a t)).hasFDerivAt.comp_hasDerivAt t
      (ha.differentiable (by simp) t).hasDerivAt)
    rw [show M ∘ a = fun s => a (s+1) from funext fun s => (haPer s).symm] at h2
    exact h1.unique h2
  intro t
  unfold weightedOriginalContourFlux
  change w (OrbitSurface.projection Γ (q (t+1))) * integratedPoincareFlux _ _ (deriv a (t+1)) (a (t+1)) =
      w (OrbitSurface.projection Γ (q t)) * integratedPoincareFlux _ _ (deriv a t) (a t)
  rw [hPeriod,OrbitSurface.projection_smul Γ δ,haPer,haD]
  exact congrArg (fun v => w (OrbitSurface.projection Γ (q t)) * v)
    (integrated_poincare_flux_actual_deck_covariance L hL hDeck δ (a t) (deriv a t))

/-- If the quotient weight sees only one short arc of an original
contour, a full-period integral is the integral over that arc. -/
theorem integral_periodic_original_flux_from_one_arc
    (F : ℝ → ℝ) (hF : Continuous F) (hPer : Periodic F 1)
    (a b : ℝ) (hab : b ≤ a+1)
    (hZero : ∀ t ∈ Ioc b (a+1), F t = 0) :
    (∫ t in (0 : ℝ)..1, F t) = ∫ t in a..b, F t := by
  have hp := hPer.intervalIntegral_add_eq 0 a
  have h0 : (∫ t in b..a+1, F t) = 0 := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc hZero |>.trans (by simp)
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := (volume : Measure ℝ)) a b)
    (hF.intervalIntegrable (μ := (volume : Measure ℝ)) b (a+1))
  rw [h0,add_zero] at he
  simpa only [zero_add] using hp.trans he.symm

/-- The unweighted flux is the original endpoint sweep for any smooth
global lift of the same written original contour. -/
theorem StraighteningAnnulus.actual_unweighted_original_contour_flux_eq_endpointSweep
    (A : StraighteningAnnulus f motion) (k : ℕ) (i : Fin n)
    (hSmooth : smoothClosedLoop Γ C (f i))
    (L : C(ℝ × (ℝ × ℝ),ℍ)) (hL : ContDiff ℝ ∞ (fun p => (L p : ℂ)))
    (hProj : ∀ t (z : ℍ), OrbitSurface.projection Γ (L (t,(z.re,Real.log z.im))) =
      (motion k).map t (OrbitSurface.projection Γ z))
    (hZero : ∀ z : ℍ, L (0,(z.re,Real.log z.im)) = z)
    (hDeck : ∀ (a : Γ) t z, L (t,originalLogHeightChart (a • z)) =
      a • L (t,originalLogHeightChart z))
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun s => (q s : ℂ)))
    (hQProj : ∀ s : unitInterval, OrbitSurface.projection Γ (q s.val) = ((f i).map s).val) :
    (∫ s in (0 : ℝ)..1, weightedOriginalContourFlux (Γ := Γ) L q (fun _ => 1) s) =
      A.endpointSweep k i := by
  let π := OrbitSurface.projection Γ
  obtain ⟨q',hq',_,_,hQ'Proj,hOriginal⟩ := A.exists_original_regular_initial_cover_path k i hSmooth
  have hProjSame (s : unitInterval) : π (q s.val) = π (q' s.val) :=
    (hQProj s).trans (hQ'Proj s).symm
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Γ (q 0) (q' 0)).mp (hProjSame 0)
  let p (s : ℝ) := originalLogHeightChart (q s)
  let p' (s : ℝ) := originalLogHeightChart (q' s)
  let M := originalLogHeightFrame (δ : SL(2, ℝ))
  have hqC := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  have hq'C := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq'.continuous
  have hEqLift (s : unitInterval) : δ • q s.val = q' s.val :=
    congrFun ((OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq
      (continuous_const_smul δ |>.comp (hqC.comp continuous_subtype_val))
      (hq'C.comp continuous_subtype_val)
      (funext fun t => (OrbitSurface.projection_smul Γ δ _).trans (hProjSame t))
      (0 : unitInterval) hδ) s
  have hEq : EqOn p' (M ∘ p) (Icc (0 : ℝ) 1) := by
    intro t ht
    change originalLogHeightChart (q' t) =
      originalLogHeightChart ((δ : SL(2, ℝ)) • originalLogHeightChart.symm (originalLogHeightChart (q t)))
    rw [originalLogHeightChart.symm_apply_apply]
    exact congrArg originalLogHeightChart (hEqLift ⟨t,ht⟩).symm
  have hP := contDiff_originalLogHeightChart_comp q hq
  have hP' := contDiff_originalLogHeightChart_comp q' hq'
  have hM := contDiff_originalLogHeightFrame (δ : SL(2, ℝ))
  have hTransfer (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : deriv p' t = fderiv ℝ M (p t) (deriv p t) := by
    have hD := ((hM.differentiable (by simp) (p t)).hasFDerivAt.comp_hasDerivAt t
      (hP.differentiable (by simp) t).hasDerivAt)
    have hU := uniqueDiffOn_Icc_zero_one t ht
    exact ((hP'.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.derivWithin hU).symm.trans
      ((derivWithin_congr hEq (hEq ht)).trans (hD.hasDerivWithinAt.derivWithin hU))
  have hI : (∫ s in (0 : ℝ)..1, weightedOriginalContourFlux (Γ := Γ) L q (fun _ => 1) s) =
      ∫ s in (0 : ℝ)..1, weightedOriginalContourFlux (Γ := Γ) L q' (fun _ => 1) s := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    unfold weightedOriginalContourFlux
    change 1 * integratedPoincareFlux _ _ (deriv p t) (p t) =
      1 * integratedPoincareFlux _ _ (deriv p' t) (p' t)
    rw [one_mul,one_mul,hTransfer t ht',hEq ht']
    exact (integrated_poincare_flux_actual_deck_covariance L hL hDeck δ (p t) (deriv p t)).symm
  rw [hI]
  simp only [weightedOriginalContourFlux,one_mul]
  exact A.integrated_actual_ambient_flux_eq_endpointSweep k i hSmooth L hL hProj hZero q' hq' hOriginal

end WP.Spectral.RelativeGeodesic
