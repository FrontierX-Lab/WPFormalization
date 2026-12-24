import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralUnitCuspArea
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingPhysicalKernel
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MeasuredPeriodHilbertReadout

/-! The actual ordinary and opened cusp have one signed width-one
period with exactly the physical positive half-cylinder Hilbert carrier. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis Axial AxisClassification

/-- A cyclic cusp occupies exactly the positive area half of the fixed
signed period measure, with its genuine angular seam. -/
theorem fixed_positive_cusp_period_area_restrict :
    fixedPositiveCuspPeriodArea =
      literalPinchingFullArea.restrict (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ico 0 1
  let T : Set (ℝ × ℝ) := univ ×ˢ Ico 0 1
  have hST : S ⊆ T := fun _ h => ⟨mem_univ _,h.2⟩
  have hS : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ico
  have hA : literalPinchingFullArea = ((volume : Measure ℝ).prod volume).restrict T := by
    unfold literalPinchingFullArea T
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [hA,Measure.restrict_restrict hS,inter_eq_left.mpr hST]
  exact Measure.prod_restrict _ _

set_option maxHeartbeats 1450000 in
-- The same actual column representatives prove injectivity and surjectivity at the seam.
/-- Every actual width-one cusp has an exact one-to-one fundamental
area-angle cell, with its exact original quotient measure. -/
theorem actual_width_one_period_geometry (g P : SL(2, ℝ))
    (hForm : inFrame P g = unipotent 1 ∨ inFrame P g = -unipotent 1)
    [DiscreteTopology (Subgroup.zpowers g)] [IsCancelSMul (Subgroup.zpowers g) ℍ] :
    let H := Subgroup.zpowers g
    let q (p : ℝ × ℝ) := OrbitSurface.projection H
      (P • UpperHalfPlane.ofComplex ⟨p.2,p.1⁻¹⟩)
    ContinuousOn q (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ∧
      InjOn q (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1) ∧
      q '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1) = univ ∧
      MeasurePreserving q fixedPositiveCuspPeriodArea (OrbitSurface.area H) := by
  intro H q
  let S : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ico 0 1
  let F (x : ℝ × ℝ) := UpperHalfPlane.ofComplex (⟨x.2,x.1⁻¹⟩ : ℂ)
  have hF (x : ℝ × ℝ) (hx : 0 < x.1) :
      (F x : ℂ) = (⟨x.2,x.1⁻¹⟩ : ℂ) := by
    have hp : 0 < (⟨x.2,x.1⁻¹⟩ : ℂ).im := inv_pos.mpr hx
    change (↑(UpperHalfPlane.ofComplex (⟨x.2,x.1⁻¹⟩ : ℂ)) : ℂ) = _
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hp]
  have hRe (x : ℝ × ℝ) (hx : 0 < x.1) : (F x).re = x.2 := congrArg Complex.re (hF x hx)
  have hIm (x : ℝ × ℝ) (hx : 0 < x.1) : (F x).im = x.1⁻¹ := congrArg Complex.im (hF x hx)
  have hQC : ContinuousOn q (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    have hA : ContinuousOn (fun x : ℝ × ℝ => x.1⁻¹) (Ioi 0 ×ˢ univ) :=
      continuous_fst.continuousOn.inv₀ (fun x hx => (show 0 < x.1 from hx.1).ne')
    have hZ : ContinuousOn (fun x : ℝ × ℝ => (⟨x.2,x.1⁻¹⟩ : ℂ)) (Ioi 0 ×ˢ univ) :=
      Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        (continuous_snd.continuousOn.prodMk hA)
    have hOf : ContinuousOn UpperHalfPlane.ofComplex UpperHalfPlane.upperHalfPlaneSet := by
      intro z hz
      exact (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ)) hz).continuousAt.continuousWithinAt
    exact (OrbitSurface.continuous_projection H).comp_continuousOn
      ((Homeomorph.smul P).continuous.comp_continuousOn
        (hOf.comp hZ (fun x hx => by
          change 0 < x.1⁻¹
          exact inv_pos.mpr hx.1)))
  have hInj : InjOn q S := by
    intro x hx y hy hxy
    obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff H _ _).mp hxy
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp γ.property
    have hG : (γ : SL(2, ℝ)) • (P • F x) = P • F y := hγ
    rw [← hn,framed_parabolic_zpow P g 1 hForm,mul_one] at hG
    have hE := (isometry_smul ℍ P).injective hG
    have hY := congrArg UpperHalfPlane.im hE
    rw [UpperHalfPlane.vadd_im,hIm x hx.1,hIm y hy.1] at hY
    have hX := congrArg UpperHalfPlane.re hE
    rw [UpperHalfPlane.vadd_re,hRe x hx.1,hRe y hy.1] at hX
    have hn₀ : (-1 : ℤ) < n := by
      exact_mod_cast (show (-1 : ℝ) < (n : ℝ) by linarith only [hx.2.2,hy.2.1,hX])
    have hn₁ : n < (1 : ℤ) := by
      exact_mod_cast (show (n : ℝ) < 1 by linarith only [hx.2.1,hy.2.2,hX])
    have hn' : n = 0 := by omega
    rw [hn',Int.cast_zero,zero_add] at hX
    exact Prod.ext (inv_injective hY) hX
  have hSurj : q '' S = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨w,rfl⟩ := OrbitSurface.projection_surjective H z
    let x := P⁻¹ • w
    have hx : P • x = w := by simp [x]
    let p := (x.im⁻¹,Int.fract x.re)
    have hp : p ∈ S := ⟨inv_pos.mpr x.im_pos,Int.fract_nonneg _,Int.fract_lt_one _⟩
    refine ⟨p,hp,?_⟩
    let n : ℤ := Int.floor x.re
    let γ : H := ⟨g^n,Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩⟩
    apply (OrbitSurface.projection_eq_iff H _ _).mpr
    refine ⟨γ,?_⟩
    change g^n • (P • F p) = w
    rw [framed_parabolic_zpow P g 1 hForm,mul_one,← hx]
    apply congrArg (fun y : ℍ => P • y)
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change ((n : ℝ) +ᵥ F p).re = x.re
      rw [UpperHalfPlane.vadd_re,hRe p hp.1,add_comm]
      exact Int.fract_add_floor x.re
    · change ((n : ℝ) +ᵥ F p).im = x.im
      rw [UpperHalfPlane.vadd_im,hIm p hp.1]
      exact inv_inv x.im
  have hM : MeasurePreserving q fixedPositiveCuspPeriodArea (OrbitSurface.area H) :=
    actual_original_unit_cusp_fixed_period_area g P hForm
  exact ⟨hQC,hInj,hSurj,hM⟩

set_option maxHeartbeats 1450000 in
-- The same actual column representatives prove injectivity and surjectivity at the seam.
/-- Every actual width-one cusp has an exact one-to-one fundamental
area-angle cell, giving an onto original Hilbert isometry. -/
theorem exists_actual_width_one_period_hilbert (g P : SL(2, ℝ))
    (hForm : inFrame P g = unipotent 1 ∨ inFrame P g = -unipotent 1)
    [DiscreteTopology (Subgroup.zpowers g)] [IsCancelSMul (Subgroup.zpowers g) ℍ] :
    let H := Subgroup.zpowers g
    let q (p : ℝ × ℝ) := OrbitSurface.projection H
      (P • UpperHalfPlane.ofComplex ⟨p.2,p.1⁻¹⟩)
    ∃ E : Lp ℂ 2 (OrbitSurface.area H) →ₗᵢ[ℂ] Lp ℂ 2 fixedPositiveCuspPeriodArea,
      Function.Surjective E ∧ ∀ f : Lp ℂ 2 (OrbitSurface.area H),
        E f =ᵐ[fixedPositiveCuspPeriodArea] f ∘ q := by
  intro H q
  obtain ⟨hQC,hInj,hSurj,hM⟩ := actual_width_one_period_geometry g P hForm
  rw [fixed_positive_cusp_period_area_restrict] at hM ⊢
  exact exists_measured_period_hilbert_readout literalPinchingFullArea (OrbitSurface.area H)
    _ (measurableSet_Ioi.prod measurableSet_Ico) q
    (hQC.mono (prod_mono subset_rfl (subset_univ _))) hInj hSurj hM

end WP.V5.Spectral.SchulzeExact
