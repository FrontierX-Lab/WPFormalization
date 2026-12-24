import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderDiagonalHolomorphy
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalGreenSoftWeights
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenCuspAreaIntegral
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenWaistAreaIntegral
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCylinderDiagonalDisplacement
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalPhysicalGreenPartitionTrace

/-! Read the complex soft-tail integral as the actual weighted complete
cyclic model correction of the original real initial geometric trace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open WP.V5.Stage1.FermiCollar WP.Geometry.HyperbolicModel Axial Axial.Classification
open Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.SchulzeExact

private abbrev Rep := {n : ℤ // n ≠ 0}

/-- The exact complete nonidentity model correction, in the common
signed area coordinate on the retained half and its original cusp limit. -/
def physicalCyclicGreenTail (ell : ℝ≥0) (A : ℝ) (W : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ a in Ioi A, (W a : ℂ) * ∑' n : Rep,
    freeHyperbolicResolventKernel z (pinchingCylinderDiagonalDisplacement ell a n.val)

/-- The full nonidentity model correction is joint across the original
positive model and the marked cusp at zero for one physical cutoff. -/
theorem physical_cyclic_green_tail_continuousOn
    (A : ℝ) (hA : 0 < A) (W : ℝ → ℝ) (hW : Continuous W)
    (hWBound : ∀ a, ‖W a‖ ≤ 1) :
    ContinuousOn (fun p : ℝ≥0 × ℂ => physicalCyclicGreenTail p.1 A W p.2)
      {p | 1 / 2 < p.2.re} :=
  free_hyperbolic_cylinder_diagonal_weighted_tail_continuousOn A hA
    (fun _ => W) (hW.comp continuous_snd) (fun _ => hWBound)

/-- The complete weighted model term is holomorphic at every fixed
waist, including the unmodified unit-width cusp model. -/
theorem physical_cyclic_green_tail_analyticOnNhd
    (ell : ℝ≥0) (A : ℝ) (hA : 0 < A) (W : ℝ → ℝ) (hW : Measurable W)
    (hWBound : ∀ a, ‖W a‖ ≤ 1) :
    AnalyticOnNhd ℂ (physicalCyclicGreenTail ell A W) {z | 1 / 2 < z.re} :=
  free_hyperbolic_cylinder_diagonal_weighted_tail_analyticOnNhd ell A hA W hW hWBound

private def physicalTailIntegrand (ell : ℝ≥0) (A : ℝ) (W : ℝ → ℝ) (z : ℂ) : ℝ → ℂ :=
  (Ioi A).indicator fun a => (W a : ℂ) * ∑' n : Rep,
    freeHyperbolicResolventKernel z (pinchingCylinderDiagonalDisplacement ell a n.val)

set_option maxHeartbeats 750000 in
-- The positive-distance restriction gives the global clipped measurable extension.
private theorem physical_tail_integrand_measurable
    (ell : ℝ≥0) (A : ℝ) (hA : 0 < A) (W : ℝ → ℝ) (hW : Measurable W)
    (z : ℂ) (hz : 1 / 2 < z.re) : Measurable (physicalTailIntegrand ell A W z) := by
  let T (n : Rep) (a : ℝ) := pinchingCylinderDiagonalDisplacement ell (max A a) n.val
  have hPos (n : Rep) (a : ℝ) : 0 < T n a := by
    have ha : 0 < max A a := hA.trans_le (le_max_left _ _)
    have hn : (n.val : ℝ) ≠ 0 := by exact_mod_cast n.property
    exact (sq_pos_of_ne_zero (mul_ne_zero ha.ne' hn)).trans_le
      (pinchingCylinderDiagonalDisplacement_lower ell (max A a) n.val ell.property)
  have hK (n : Rep) : Measurable (fun a => freeHyperbolicResolventKernel z (T n a)) := by
    apply Continuous.measurable
    have hT : Continuous (T n) :=
      (continuous_pinchingCylinderDiagonalDisplacement n.val).comp
        (continuous_const.prodMk (continuous_const.max continuous_id))
    let g (a : ℝ) : ℂ × ℝ := (z,T n a)
    have hg : Continuous g := continuous_const.prodMk hT
    have hPos' (a : ℝ) : g a ∈ {p : ℂ × ℝ | 0 < p.1.re ∧ 0 < p.2} :=
      ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hz,hPos n a⟩
    exact free_hyperbolic_resolvent_kernel_continuousOn.comp_continuous hg hPos'
  have he : physicalTailIntegrand ell A W z = (Ioi A).indicator (fun a =>
      (W a : ℂ) * ∑' n : Rep,freeHyperbolicResolventKernel z (T n a)) := by
    funext a
    by_cases ha : a ∈ Ioi A
    · rw [physicalTailIntegrand,indicator_of_mem ha,indicator_of_mem ha]
      have hMax : max A a = a := max_eq_right ha.le
      simp only [T,hMax]
    · rw [physicalTailIntegrand,indicator_of_notMem ha,indicator_of_notMem ha]
  rw [he]
  exact ((Complex.continuous_ofReal.measurable.comp hW).mul (Measurable.tsum hK)).indicator
    measurableSet_Ioi

private theorem physical_tail_integrand_data
    (ell : ℝ≥0) (A : ℝ) (hA : 0 < A) (W : ℝ → ℝ) (hW : Measurable W)
    (hWBound : ∀ a, ‖W a‖ ≤ 1) (z : ℂ) (hz : 1 / 2 < z.re) :
    let f := physicalTailIntegrand ell A W z
    Measurable f ∧ Integrable f ∧ (∀ a ≤ A, f a = 0) ∧
      (∫ a,f a) = physicalCyclicGreenTail ell A W z := by
  intro f
  have hI := (free_hyperbolic_cylinder_diagonal_weighted_tail ell A hA W hW hWBound z hz).1
  refine ⟨physical_tail_integrand_measurable ell A hA W hW z hz,
    (integrable_indicator_iff measurableSet_Ioi).mpr hI,fun a ha =>
      indicator_of_notMem (show a ∉ Ioi A from not_lt_of_ge ha) _,?_⟩
  exact integral_indicator measurableSet_Ioi

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The attached original funnel and the marked cusp use the same
squared signed-area complement, through their actual localized lifts. -/
theorem physical_signed_area_green_lift_weight
    (V : Set ℍ) (χQ : OrbitSurface Γ → ℝ) (rad : ℍ → ℝ)
    (left right : ℝ) (h : left < right)
    (hIn : ∀ x ∈ V,
      χQ (OrbitSurface.projection Γ x) = physicalEndExteriorCutoff left right (-rad x))
    (hOut : ∀ x ∉ V, -rad x ≤ left) (x : ℍ) :
    signedAreaGreenComplementWeight left right (rad x) =
      1 - (actualGreenEndCutoffLift V χQ x)^2 := by
  by_cases hx : x ∈ V
  · rw [actualGreenEndCutoffLift,indicator_of_mem hx]
    exact congrArg (fun y : ℝ => 1 - y^2) (hIn x hx).symm
  · rw [actualGreenEndCutoffLift,indicator_of_notMem hx,signedAreaGreenComplementWeight,
      (physical_end_cutoffs_left h (hOut x hx)).1]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- An ordinary cusp's compact complement weight is exactly its
original squared localizer read in reciprocal height. -/
theorem physical_unit_cusp_green_lift_weight
    (V : Set ℍ) (χQ : OrbitSurface Γ → ℝ) (rad : ℍ → ℝ)
    (left right : ℝ) (hRight : 0 < right) (h : left < right)
    (hr : ∀ x, 0 < rad x)
    (hIn : ∀ x ∈ V,
      χQ (OrbitSurface.projection Γ x) = physicalEndExteriorCutoff left right ((rad x)⁻¹))
    (hOut : ∀ x ∉ V, (rad x)⁻¹ ≤ left) (x : ℍ) :
    unitCuspGreenComplementWeight left right (rad x) =
      1 - (actualGreenEndCutoffLift V χQ x)^2 := by
  rw [(unit_cusp_green_complement_weight left right hRight h).2.2.2 (rad x) (hr x)]
  by_cases hx : x ∈ V
  · rw [actualGreenEndCutoffLift,indicator_of_mem hx]
    exact congrArg (fun y : ℝ => 1 - y^2) (hIn x hx).symm
  · rw [actualGreenEndCutoffLift,indicator_of_notMem hx,
      (physical_end_cutoffs_left h (hOut x hx)).1]

private theorem original_model_initial_diagonal_tail_readout
    (γ : Γ) (hPow : Function.Injective (fun n : ℤ => γ^n))
    (ell : ℝ≥0) (A : ℝ) (hA : 0 < A) (W : ℝ → ℝ) (hW : Measurable W)
    (hWBound : ∀ a, ‖W a‖ ≤ 1) (hWZero : ∀ a ≤ A, W a = 0)
    (rad : ℍ → ℝ) (χ : ℍ → ℝ) (D : Set ℍ)
    (hWeight : ∀ x, W (rad x) = 1 - χ x ^ 2)
    (hDistance : ∀ x (n : Rep), 2 * (Real.cosh (dist x (γ^(n : ℤ) • x)) - 1) =
      pinchingCylinderDiagonalDisplacement ell (rad x) n.val)
    (hArea : ∀ f : ℝ → ℂ, Measurable f → Integrable f → (∀ a ≤ A, f a = 0) →
      IntegrableOn (f ∘ rad) D ∧ (∫ x in D,f (rad x)) = ∫ a,f a)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) :
    let J (x : ℍ) := (1 - χ x^2) * originalInitialCyclicModelRow γ r w x
    IntegrableOn J D ∧
      (∫ x in D, J x) = (physicalCyclicGreenTail ell A W (r : ℂ) -
        physicalCyclicGreenTail ell A W (w : ℂ)).re := by
  intro J
  let T (v : ℝ) (x : ℍ) (n : Rep) :=
    freeHyperbolicGreenProfile (v : ℂ) (dist x (γ^(n : ℤ) • x))
  have hS (v : ℝ) (hv : 1 < v) (x : ℍ) : Summable (T v x) :=
    ((actual_free_green_lift_abs_summable Γ v hv x x).comp_injective
      (hPow.comp (Subtype.val_injective : Function.Injective (fun n : Rep => (n : ℤ))))).of_norm
  let f (v : ℝ) := physicalTailIntegrand ell A W (v : ℂ)
  have hF (v : ℝ) (hv : 1 < v) :
      IntegrableOn (f v ∘ rad) D ∧
        (∫ x in D,f v (rad x)) = physicalCyclicGreenTail ell A W (v : ℂ) := by
    have hRe : 1 / 2 < (v : ℂ).re := by change 1/2 < v; linarith
    obtain ⟨hM,hI,hOff,hV⟩ := physical_tail_integrand_data ell A hA W hW hWBound (v : ℂ) hRe
    obtain ⟨hI',hV'⟩ := hArea (f v) hM hI hOff
    exact ⟨hI',hV'.trans hV⟩
  have hPoint (v : ℝ) (x : ℍ) : f v (rad x) =
      (W (rad x) : ℂ) * ∑' n : Rep, T v x n := by
    by_cases hx : rad x ∈ Ioi A
    · rw [show f v = physicalTailIntegrand ell A W (v : ℂ) from rfl,physicalTailIntegrand,
        indicator_of_mem hx]
      congr 1
      apply tsum_congr
      intro n
      change freeHyperbolicResolventKernel (v : ℂ)
        (pinchingCylinderDiagonalDisplacement ell (rad x) n.val) =
        freeHyperbolicResolventKernel (v : ℂ) (2 * (Real.cosh (dist x (γ^(n : ℤ) • x)) - 1))
      rw [hDistance]
    · rw [show f v = physicalTailIntegrand ell A W (v : ℂ) from rfl,physicalTailIntegrand,
        indicator_of_notMem hx,hWZero _ (le_of_not_gt hx),Complex.ofReal_zero,zero_mul]
  have hJ : J = fun x => (f r (rad x) - f w (rad x)).re := by
    funext x
    change (1 - χ x^2) * (∑' n : Rep,((T r x n).re - (T w x n).re)) = _
    rw [hPoint,hPoint,← mul_sub,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,← hWeight,← (hS r hr x).tsum_sub (hS w hw x)]
    congr 1
    have hRe := (Complex.reCLM.map_tsum ((hS r hr x).sub (hS w hw x))).symm
    simpa only [Complex.reCLM_apply,Complex.sub_re,Pi.sub_apply] using hRe
  have hr' : IntegrableOn (fun x => f r (rad x)) D := (hF r hr).1
  have hw' : IntegrableOn (fun x => f w (rad x)) D := (hF w hw).1
  rw [hJ]
  refine ⟨(hr'.sub hw').re,?_⟩
  change (∫ x in D,RCLike.re (f r (rad x) - f w (rad x))) = _
  calc
    _ = (∫ x in D, f r (rad x) - f w (rad x)).re := integral_re (hr'.sub hw')
    _ = ((∫ x in D,f r (rad x)) - ∫ x in D,f w (rad x)).re :=
      congrArg Complex.re (integral_sub hr' hw')
    _ = _ := by rw [(hF r hr).2,(hF w hw).2]

/-- The ordinary unit cusp model of the original geometric trace has the
direct complex half-plane correction read through reciprocal physical height. -/
theorem original_unit_cusp_green_complement_tail_readout
    (P : SL(2, ℝ)) (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (hForm : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (A : ℝ) (hA : 0 < A) (W : ℝ → ℝ) (hW : Measurable W)
    (hWBound : ∀ a, ‖W a‖ ≤ 1) (hWZero : ∀ a ≤ A, W a = 0)
    (χ : ℍ → ℝ) (hWeight : ∀ x, W (((P⁻¹ • x : ℍ).im)⁻¹) = 1 - χ x ^ 2)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) :
    let D := (fun x : ℍ => P • x) '' {x : ℍ | x.re ∈ Ico 0 1}
    let J (x : ℍ) := (1 - χ x^2) * originalInitialCyclicModelRow γ r w x
    IntegrableOn J D ∧ (∫ x in D,J x) =
      (physicalCyclicGreenTail 0 A W (r : ℂ) - physicalCyclicGreenTail 0 A W (w : ℂ)).re := by
  intro D J
  let rad (x : ℍ) := ((P⁻¹ • x : ℍ).im)⁻¹
  have hDistance (x : ℍ) (n : Rep) : 2 * (Real.cosh (dist x (γ^(n : ℤ) • x)) - 1) =
      pinchingCylinderDiagonalDisplacement 0 (rad x) n.val := by
    let u := P⁻¹ • x
    have he : P • u = x := smul_inv_smul _ _
    have hC : 2 * (Real.cosh (dist (P • u) (γ^(n : ℤ) • (P • u))) - 1) =
        ((n.val : ℝ)/u.im)^2 := by
      change 2 * (Real.cosh (dist (P • u) (((γ^(n : ℤ) : Γ) : SL(2, ℝ)) • (P • u))) - 1) = _
      rw [Subgroup.coe_zpow,framed_parabolic_zpow P γ 1 hForm,mul_one,
        (isometry_smul ℍ P).dist_eq,UpperHalfPlane.cosh_dist']
      simp only [UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_im]
      field_simp [u.im_pos.ne']
      ring
    rw [he] at hC
    rw [hC,pinchingCylinderDiagonalDisplacement_zero]
    unfold rad
    rw [div_eq_mul_inv,mul_comm]
  exact original_model_initial_diagonal_tail_readout γ
    (original_unit_cusp_cyclic_power_data γ hγ P hForm).1 0 A hA W hW hWBound hWZero
    rad χ D hWeight hDistance
    (fun f hf hI hOff => by
      obtain ⟨hI',hVal⟩ := original_cusp_period_reciprocal_height_integral P f hf A hA
        hI.integrableOn hOff
      refine ⟨hI',hVal.trans ?_⟩
      rw [← integral_indicator measurableSet_Ioi]
      apply congrArg (fun v : ℝ → ℂ => ∫ a,v a)
      funext a
      by_cases ha : a ∈ Ioi A
      · exact indicator_of_mem ha _
      · rw [indicator_of_notMem ha,hOff a (le_of_not_gt ha)]) r w hr hw

/-- The complete hyperbolic model of the original marked boundary uses
the same tail in its true signed area variable and physical cyclic period. -/
theorem original_marked_waist_green_complement_tail_readout
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g^k ≠ γ)
    (k : ℝ) (hk : |k| = translationLength (γ : SL(2, ℝ)))
    (A : ℝ) (hA : 0 < A) (W : ℝ → ℝ) (hW : Measurable W)
    (hWBound : ∀ a, ‖W a‖ ≤ 1) (hWZero : ∀ a ≤ A, W a = 0)
    (χ : ℍ → ℝ) (hWeight : ∀ x, W (k * (coordinates γ hγ x).1) = 1 - χ x ^ 2)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) :
    let B := (γ : SL(2, ℝ))
    let ell : ℝ≥0 := ⟨translationLength B,(translationLength_pos B hγ).le⟩
    let H := Subgroup.zpowers B
    let _ : DiscreteTopology H := cyclic_discreteTopology B hγ
    let _ : IsCancelSMul H ℍ := cyclic_isCancelSMul B hγ
    let D := OrbitSurface.fundamentalDomain H
    let J (x : ℍ) := (1 - χ x^2) * originalInitialCyclicModelRow γ r w x
    IntegrableOn J D ∧ (∫ x in D,J x) =
      (physicalCyclicGreenTail ell A W (r : ℂ) - physicalCyclicGreenTail ell A W (w : ℂ)).re := by
  intro B ell H hDisc hFree D J
  let rad (x : ℍ) := k * (coordinates B hγ x).1
  have hDistance (x : ℍ) (n : Rep) : 2 * (Real.cosh (dist x (γ^(n : ℤ) • x)) - 1) =
      pinchingCylinderDiagonalDisplacement ell (rad x) n.val := by
    let p := axialFermiChart B hγ x
    let L := translationLength B
    let P := conjugator B hγ
    have hX : x = P • fermiPoint p.1 (L*p.2) :=
      (axialFermiChart B hγ).injective (axialFermiChart_frame B hγ p).symm
    have hS : (coordinates B hγ x).1 = Real.sinh p.1 := by
      dsimp only [p]
      rw [axialFermiChart_formula,Real.sinh_arsinh]
    have hEll : 0 < L := translationLength_pos B hγ
    have hD := actual_axial_repetition_diagonal_displacement L p.1 (L*p.2) hEll n.val
    dsimp only at hD
    have hShift : fermiPoint p.1 (L*(p.2+(n : ℝ))) =
        diagonal ((n : ℝ)*L) • fermiPoint p.1 (L*p.2) := by
      rw [show L*(p.2+(n : ℝ)) = L*p.2+(n : ℝ)*L by ring,fermiPoint_shift,diagonal_smul]
    have hEq : dist x (γ^(n : ℤ) • x) = dist (fermiPoint p.1 (L*p.2))
        (diagonal ((n : ℝ)*L) • fermiPoint p.1 (L*p.2)) := by
      change dist x (B^(n : ℤ) • x) = _
      rw [hX,actual_frame_fermi_zpow B hγ n.val p,hShift,(isometry_smul ℍ P).dist_eq]
    rw [hEq,hD]
    have hSign : k^2 = L^2 := by rw [← sq_abs k,hk]
    change pinchingCylinderDiagonalDisplacement L (L * Real.sinh p.1) n.val =
      pinchingCylinderDiagonalDisplacement L (rad x) n.val
    simp only [rad,pinchingCylinderDiagonalDisplacement,hS,mul_pow,hSign]
  exact original_model_initial_diagonal_tail_readout γ
    (original_hyperbolic_cyclic_power_data γ hγ hPrim).1 ell A hA W hW hWBound hWZero
    rad χ D hWeight hDistance
    (fun f hf hI _ => original_hyperbolic_period_signed_area_integral B hγ k hk f hf hI) r w hr hw

end WP.V5.Spectral.SchulzeExact
