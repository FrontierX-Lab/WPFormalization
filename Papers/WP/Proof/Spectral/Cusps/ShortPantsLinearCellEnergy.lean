import Papers.WP.Proof.Geometry.ActualGraphTrialExactEnergy.ActualGraphCellSeams
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialCellEnergy
import Papers.WP.Proof.Geometry.ActualGlobalTrialEnergy.ActualNativePeriodCellCover

/-! Unit radial displacement carries unit physical Dirichlet density on
the original period cell, for either inward orientation. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut Axial Axial.Classification
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicCompactCore Axial.CyclicCoordinates ConvexDomain

/-- Exact original weak energy on the primitive half-open cell wherever
the actual quotient function is signed radial distance. -/
theorem actual_linear_radial_cell_energy (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : Classes.Primitive Γ) (lo hi s : ℝ) (hlo : lo < hi) (hs : |s| = 1)
    (u : OrbitSurface Γ → ℂ) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn upperPlane (planeLift Γ u) gx gy)
    (hVal : ∀ p : Plane, p.1 ∈ Ioo lo hi →
      u (OrbitSurface.projection Γ ((actualPrimitiveFermiChart Γ c).symm p)) =
        ((s * p.1 : ℝ) : ℂ)) :
    actualWeakPieceEnergy ((actualPrimitiveFermiChart Γ c).symm '' (Ioo lo hi ×ˢ Ico (0 : ℝ) 1)) gx gy =
      ENNReal.ofReal (Classes.length Γ c * (Real.sinh hi - Real.sinh lo)) := by
  let ell := Classes.length Γ c
  let A := classDeck Γ c
  have hA := classDeck_hyperbolic Γ c
  let P := conjugator A hA
  let W := framedOpenSet P (physicalFermiStrip ell lo hi)
  let L : Plane →L[ℝ] ℂ := (s • Complex.ofRealCLM).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let f : Plane → ℂ := L
  have hf (p : Plane) : f p = ((s * p.1 : ℝ) : ℂ) := by simp [f,L,Complex.real_smul]
  have hOpen : IsOpen (openCylinder lo hi) :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hW : IsOpen W := isOpen_framedOpenSet _ (isOpen_physicalFermiStrip _ _ _)
  have hDx : (fun p => fderiv ℝ f p (1,0)) = fun _ => (s : ℂ) := by
    funext p
    change fderiv ℝ L p (1,0) = _
    rw [L.fderiv]
    simpa only [one_mul, mul_one] using hf (1,0)
  have hDy : (fun p => fderiv ℝ f p (0,1)) = 0 := by
    funext p
    change fderiv ℝ L p (0,1) = _
    rw [L.fderiv]
    change L (0,1) = (0 : ℂ)
    simpa only [mul_zero,Complex.ofReal_zero] using hf (0,1)
  have hLocal := weakGradientOn_of_C1 hOpen f L.contDiff.contDiffOn
  rw [hDx,hDy] at hLocal
  have hPeriodic : cylinderPeriodic f := by
    intro r theta
    rw [hf,hf]
  let dx : Plane → ℂ := fun _ => (s : ℂ)
  let X := moebiusWeakGradientX P (fermiWeakGradientX ell dx 0) (fermiWeakGradientY ell dx 0)
  let Y := moebiusWeakGradientY P (fermiWeakGradientX ell dx 0) (fermiWeakGradientY ell dx 0)
  let V := periodicCyclicFunction A hA f hPeriodic
  have hCyc : WeakGradientOn W (planeLift (Subgroup.zpowers A) V) X Y := by
    simpa only [W,X,Y,P,ell,dx,V,A,original_class_deck_length] using
      actual_cyclic_lift_weakGradient A hA lo hi f dx 0 hPeriodic hLocal
  have hEq : EqOn (planeLift (Subgroup.zpowers A) V) (planeLift Γ u) W := by
    intro x hx
    let z : ℍ := ⟨⟨x.1,x.2⟩,hx.1⟩
    have hW' : (z.re,z.im) ∈ framedOpenSet (actualCutLiftFrame Γ c 1)
        (physicalFermiStrip ell lo hi) := by
      have hFrameEq : actualCutLiftFrame Γ c 1 = P := by
        simp only [actualCutLiftFrame,Subgroup.coe_one,one_mul]
        rfl
      rw [hFrameEq]
      exact hx
    obtain ⟨p,hp,he⟩ := actual_lift_point_of_framed_strip Γ c 1 lo hi z hW'
    have he' : (actualPrimitiveFermiChart Γ c).symm p = z := by
      simpa only [actualCutLiftFermiChart_symm,Subgroup.coe_one,one_smul] using he
    change planeLift _ _ (z.re,z.im) = planeLift Γ u (z.re,z.im)
    rw [actual_planeLift_projection, actual_planeLift_projection]
    dsimp only [V]
    rw [periodicCyclicFunction_projection]
    change f ((actualPrimitiveFermiChart Γ c) z) = _
    rw [← he', Homeomorph.apply_symm_apply, hf]
    exact (hVal p hp).symm
  have hLocal' := weakGradientOn_congr_function hW.measurableSet hEq hCyc
  have hGrad := weakGradientOn_unique hW (weakGradientOn_mono (fun _ h => h.1) hw) hLocal'
  have hx := (ae_restrict_iff' hW.measurableSet).mp hGrad.1
  have hy := (ae_restrict_iff' hW.measurableSet).mp hGrad.2
  have hup := upperHalfPlane_ae_of_plane_ae (hx.and hy)
  let S := (actualPrimitiveFermiChart Γ c).symm '' cylinderCell lo hi
  have hS : MeasurableSet S :=
    (actualPrimitiveFermiChart Γ c).symm.measurableEmbedding.measurableSet_image.mpr
      (measurableSet_Ioo.prod measurableSet_Icc)
  have hEqCell : actualWeakPieceEnergy S gx gy = actualWeakPieceEnergy S X Y := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hup, ae_restrict_mem hS] with z hz hzS
    have hzW : (z.re,z.im) ∈ W := by
      obtain ⟨p,hp,rfl⟩ := hzS
      rw [actualPrimitiveFermiChart_inverse_frame]
      have hPlane : (((classAxisFrame Γ c) • fermiPoint p.1 (ell * p.2)).re,
          ((classAxisFrame Γ c) • fermiPoint p.1 (ell * p.2)).im) =
            moebiusPlane P (fermiPlane ell p) := by
        rw [show fermiPlane ell p =
          ((fermiPoint p.1 (ell * p.2)).re, (fermiPoint p.1 (ell * p.2)).im) from rfl,
          moebiusPlane_actual]
        rfl
      rw [hPlane]
      have hF := fermiPlane_maps_strip ell lo hi (Classes.length_pos Γ c).ne' hp.1
      exact ⟨moebiusPlane_maps_upper P hF.1, by
        change moebiusPlane P⁻¹ (moebiusPlane P (fermiPlane ell p)) ∈ physicalFermiStrip ell lo hi
        rw [moebiusPlane_inv P _ hF.1]
        exact hF⟩
    rw [hz.1 hzW,hz.2 hzW]
  have hFrame : S = (fun z : ℍ => P • z) '' actualFermiCell ell lo hi := by
    unfold S actualFermiCell
    rw [image_image]
    exact Set.EqOn.image_eq fun p _ => actualPrimitiveFermiChart_inverse_frame Γ c p
  have hSeam := Measure.restrict_congr_set (actual_primitive_Fermi_angular_seam_ae Γ c (Ioo lo hi))
  calc
    _ = actualWeakPieceEnergy S gx gy := by unfold actualWeakPieceEnergy; rw [hSeam]; rfl
    _ = actualWeakPieceEnergy S X Y := hEqCell
    _ = ∫⁻ p, ENNReal.ofReal (cylinderWeakPhysicalDensity ell dx 0 p) ∂modeCellMeasure lo hi := by
      rw [hFrame]
      have h := actual_cyclic_weak_energy_eq A hA lo hi dx 0
      rw [show translationLength A = ell from original_class_deck_length Γ c] at h
      exact h
    _ = _ := by
      simp only [cylinderWeakPhysicalDensity,dx,Complex.norm_real,Real.norm_eq_abs,hs,one_pow,mul_one,
        Pi.zero_apply,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,add_zero]
      unfold modeCellMeasure
      change (∫⁻ p in Ioo lo hi ×ˢ Icc (0 : ℝ) 1,
        ENNReal.ofReal (ell * Real.cosh p.1) ∂((volume : Measure ℝ).prod volume)) = _
      rw [setLIntegral_prod _ (by fun_prop)]
      simp only [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,
        ENNReal.ofReal_one,mul_one]
      have hInt : IntegrableOn (fun r : ℝ => ell * Real.cosh r) (Ioo lo hi) :=
        ((continuous_const.mul Real.continuous_cosh).integrableOn_Icc (a := lo) (b := hi)).mono_set
          Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hInt
        (Eventually.of_forall (fun r => mul_nonneg (Classes.length_pos Γ c).le (Real.cosh_pos r).le))]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlo.le,
        intervalIntegral.integral_const_mul]
      congr 1
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => Real.hasDerivAt_sinh r)
        (Real.continuous_cosh.intervalIntegrable lo hi)

end WP.V5.Spectral.ShortPantsResidual
