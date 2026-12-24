import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPinchingGreenRowReadout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingCyclicMeasure
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralUnitCuspArea
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingPhysicalKernel

/-! The exact marked cyclic model has the literal signed fixed-area
Green row on its complete physical cell and the positive half-cell at zero. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel Axial AxisClassification WP.Geometry.HyperbolicMargulis

/-- Coordinates of the original cyclic Green model used for the
common operator throughout the pinching family. -/
def literalMarkedMeasuredPoint (s : ℝ≥0) (p : ℝ × ℝ) : ℍ :=
  if h : 0 < (s : ℝ) then literalPositivePinchingPoint s h p.1 p.2
  else literalPinchingEndpointFrame • UpperHalfPlane.ofComplex ⟨p.2,p.1⁻¹⟩

/-- The active original area on the common signed model Hilbert plane. -/
def literalMarkedMeasuredArea (s : ℝ≥0) : Measure (ℝ × ℝ) :=
  if s = 0 then fixedPositiveCuspPeriodArea else literalPinchingFullArea

private theorem literal_endpoint_marked_inverse_period :
    inFrame literalPinchingEndpointFrame (literalPinchingMarkedWord 0)⁻¹ = -unipotent 1 := by
  let g := literalPinchingMarkedWord 0
  let P := literalPinchingEndpointFrame
  have hD : pinchingUpperTriangularDeck (Real.exp (0/2)) (Real.exp_ne_zero _) = unipotent 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pinchingUpperTriangularDeck,unipotent]
  have h := literal_pinching_world_frame_conjugacy 0
  rw [literal_pinching_world_frame_zero,hD] at h
  have h' : inFrame P (-g⁻¹) = unipotent 1 := by
    unfold inFrame
    rw [mul_assoc,h,← mul_assoc,inv_mul_cancel,one_mul]
  rw [inFrame_neg] at h'
  exact neg_eq_iff_eq_neg.mp h'

/-- The primitive marked cusp uses the signed unit period in its exact
opening frame. -/
theorem actual_literal_endpoint_marked_inverse_period :
    inFrame literalPinchingEndpointFrame (literalPinchingMarkedWord 0)⁻¹ = -unipotent 1 :=
  literal_endpoint_marked_inverse_period

/-- The identical original model projection is measure preserving at
positive length and at the actual parabolic opening. -/
theorem actual_literal_marked_measured_period (s : ℝ≥0)
    [DiscreteTopology (Subgroup.zpowers (literalPinchingMarkedWord s))]
    [IsCancelSMul (Subgroup.zpowers (literalPinchingMarkedWord s)) ℍ] :
    let H := Subgroup.zpowers (literalPinchingMarkedWord s)
    MeasurePreserving (OrbitSurface.projection H ∘ literalMarkedMeasuredPoint s)
      (literalMarkedMeasuredArea s) (OrbitSurface.area H) := by
  dsimp only
  by_cases hs : s = 0
  · subst s
    let g := literalPinchingMarkedWord 0
    let H := Subgroup.zpowers g
    have hTransfer (H' : Subgroup SL(2, ℝ)) [DiscreteTopology H'] [IsCancelSMul H' ℍ]
        (hH : H' = Subgroup.zpowers g⁻¹) :
        MeasurePreserving (fun p : ℝ × ℝ => OrbitSurface.projection H'
          (literalPinchingEndpointFrame • UpperHalfPlane.ofComplex ⟨p.2,p.1⁻¹⟩))
          fixedPositiveCuspPeriodArea (OrbitSurface.area H') := by
      subst H'
      exact actual_original_unit_cusp_fixed_period_area g⁻¹ literalPinchingEndpointFrame
        (Or.inr literal_endpoint_marked_inverse_period)
    let : DiscreteTopology H := inferInstanceAs
      (DiscreteTopology (Subgroup.zpowers (literalPinchingMarkedWord ((0 : ℝ≥0) : ℝ))))
    let : IsCancelSMul H ℍ := inferInstanceAs
      (IsCancelSMul (Subgroup.zpowers (literalPinchingMarkedWord ((0 : ℝ≥0) : ℝ))) ℍ)
    have h := hTransfer H (show Subgroup.zpowers g⁻¹ = H from Subgroup.zpowers_inv).symm
    have hPoint : (OrbitSurface.projection H ∘ literalMarkedMeasuredPoint 0) =
        (fun p : ℝ × ℝ => OrbitSurface.projection H
          (literalPinchingEndpointFrame • UpperHalfPlane.ofComplex ⟨p.2,p.1⁻¹⟩)) := by
      funext p
      simp only [Function.comp_apply,literalMarkedMeasuredPoint,
        dite_eq_right (show ¬ 0 < ((0 : ℝ≥0) : ℝ) by norm_num)]
    change MeasurePreserving (OrbitSurface.projection H ∘ literalMarkedMeasuredPoint 0)
      (literalMarkedMeasuredArea 0) (OrbitSurface.area H)
    rw [hPoint,literalMarkedMeasuredArea,ite_eq_left rfl]
    exact h
  · have hpos : 0 < (s : ℝ) := lt_of_le_of_ne s.property (Ne.symm (by exact_mod_cast hs))
    have h := (actual_literal_positive_pinching_cyclic_area s hpos).2.2
    have hCell : ((volume : Measure (ℝ × ℝ)).restrict cyclicFullFermiCell) = literalPinchingFullArea := by
      unfold cyclicFullFermiCell literalPinchingFullArea
      change ((volume : Measure ℝ).prod volume).restrict _ = _
      rw [← Measure.prod_restrict,Measure.restrict_univ]
    rw [hCell] at h
    rw [literalMarkedMeasuredArea,if_neg hs]
    convert h using 1
    funext p
    rw [Function.comp_apply,literalMarkedMeasuredPoint,dite_eq_left hpos]

/-- Original Green symmetry uses the original deck inverse and is valid
before either positive or parabolic periodization. -/
theorem orbit_hyperbolic_green_kernel_symm (Γ : Subgroup SL(2,ℝ)) (z : ℂ)
    (x y : OrbitSurface Γ) : orbitHyperbolicGreenKernel Γ z x y = orbitHyperbolicGreenKernel Γ z y x := by
  obtain ⟨p,rfl⟩ := OrbitSurface.projection_surjective Γ x
  obtain ⟨q,rfl⟩ := OrbitSurface.projection_surjective Γ y
  rw [orbit_hyperbolic_green_projection,orbit_hyperbolic_green_projection]
  unfold periodizedHyperbolicGreenKernel
  rw [← (Equiv.inv Γ).tsum_eq (fun g : Γ => freeHyperbolicGreenProfile z (dist q (g • p)))]
  apply tsum_congr
  intro g
  change freeHyperbolicGreenProfile z (dist p (g • q)) = freeHyperbolicGreenProfile z (dist q (g⁻¹ • p))
  congr 1
  let A : SL(2,ℝ) := g
  change dist p (A • q) = dist q (A⁻¹ • p)
  have h := (isometry_smul ℍ A⁻¹).dist_eq p (A • q)
  rw [inv_smul_smul] at h
  exact h.symm.trans (dist_comm _ _)

/-- The actual periodized model kernel, input in the retained physical
band and output anywhere away from the null separating axis, is the
same row that drives the Hilbert operator. -/
theorem actual_literal_marked_measured_green_row (s : ℝ≥0) (z : ℂ) (a b t v : ℝ)
    (ha : 0 < a) (hb : b ≠ 0) (hZero : s = 0 → 0 < b) :
    let H := Subgroup.zpowers (literalPinchingMarkedWord s)
    let q := OrbitSurface.projection H ∘ literalMarkedMeasuredPoint s
    orbitHyperbolicGreenKernel H z (q (b,v)) (q (a,t)) =
      pinchingSeparatedGreenRow z s a b (t-v) := by
  dsimp only
  rw [orbit_hyperbolic_green_kernel_symm]
  by_cases hs : s = 0
  · subst s
    have hb' := hZero rfl
    have hPoint (x y : ℝ) (hx : 0 < x) :
        literalMarkedMeasuredPoint 0 (x,y) = literalPinchingWorldPoint 0 x y le_rfl hx := by
      rw [literalMarkedMeasuredPoint,dite_eq_right (show ¬ 0 < ((0 : ℝ≥0) : ℝ) by norm_num),
        literal_pinching_world_point_zero,
        UpperHalfPlane.ofComplex_apply_of_im_pos (inv_pos.mpr hx)]
    simp only [Function.comp_apply,hPoint a t ha,hPoint b v hb',NNReal.coe_zero]
    exact actual_literal_zero_pinching_green_row z a b t v ha hb'
  · have hpos : 0 < (s : ℝ) := lt_of_le_of_ne s.property (Ne.symm (by exact_mod_cast hs))
    simp only [literalMarkedMeasuredPoint,dif_pos hpos,Function.comp_apply]
    rw [literal_positive_pinching_point_eq_stable s hpos a t ha]
    exact actual_literal_positive_pinching_green_row s hpos z a b t v ha hb

end WP.V5.Spectral.SchulzeExact
