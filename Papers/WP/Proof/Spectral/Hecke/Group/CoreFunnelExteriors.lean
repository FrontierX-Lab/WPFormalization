import Papers.WP.Proof.Spectral.Hecke.Group.CuspTrimHeights
import Papers.WP.Proof.Spectral.Hecke.Group.FunnelAxisSemicircle
import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.FirstCuspCoreBand
import Papers.WP.Proof.Spectral.Funnel.MarkedTwoCusp.MarkedTwoCuspFrontier
import Papers.WP.Proof.Spectral.Funnel.NativeCorePI1.LiftCoreTopology
import Papers.WP.Proof.Geometry.CompactConvexTrueFaces
import Papers.WP.Proof.Geometry.KleinGeodesics

/-! The literal actual axes hull stays outside the two funnel semicircles. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.HeckeIndexTwoProof

open Set UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.BasedCarrier
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.MarkedTwoCuspProof WP.V5.Spectral.NativeCorePI1Proof
open WP.V5.Stage1.MovingObservation WP.V5.Stage1.FunnelSmoothFamily
open WP.V5.Stage1.MarkedPantsFamilyProposal
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups

private theorem semicircle_exterior_of_core_convexity
    (C : Set ℍ) (hc : GeodesicallyConvex C) (w : ℝ) (hw : 2<w)
    (hAxis : {z : ℍ | (z.re-w/2)^2+z.im^2=w^2/4-1} ⊆ frontier C)
    (q : ℍ) (hq : q∈interior C) (hqr : q.re=0) (z : ℍ) (hz : z∈C) :
    w^2/4-1≤(z.re-w/2)^2+z.im^2 := by
  let R := Real.sqrt (w^2/4-1)
  have hR : R^2=w^2/4-1 := Real.sq_sqrt (by nlinarith)
  let f : ℂ →ᴬ[ℝ] ℝ := w • Complex.reCLM.toContinuousAffineMap -
    ContinuousAffineMap.const ℝ ℂ 2
  have hF (x : ℂ) : f x= -kleinCircleForm (w/2) R x := by
    change w*x.re-2 = -kleinCircleForm (w/2) R x
    unfold kleinCircleForm
    rw [hR]
    ring
  have hqK : klein q∈interior (klein '' C) := by
    change q∈klein ⁻¹' interior (klein '' C)
    rwa [preimage_interior_klein_image]
  have hqF : f (klein q)<0 := by
    rw [hF,neg_lt_zero]
    apply (kleinCircleForm_pos_iff _ _ q).mpr
    rw [hR,hqr]
    nlinarith [sq_nonneg q.im]
  have hNo (x : ℂ) (hx : x∈interior (klein '' C)) : f x≠0 := by
    obtain ⟨p,_,rfl⟩ := interior_subset hx
    intro he
    have hp : p∈interior C := by
      rw [←preimage_interior_klein_image]
      exact hx
    have hZ := (kleinCircleForm_zero_iff (w/2) R p).mp (by simpa only [hF,neg_eq_zero] using he)
    rw [hR] at hZ
    exact disjoint_interior_frontier.le_bot ⟨hp,hAxis hZ⟩
  have hzF := affine_nonpos_of_no_interior_zero _ (convex_klein_image C hc)
    (klein q) hqK f hqF hNo (klein z) (mem_image_of_mem _ hz)
  rw [hF,neg_nonpos] at hzF
  simpa only [hR] using (kleinCircleForm_nonneg_iff (w/2) R z).mp hzF

private theorem actual_core_contains_interior_vertical_point (s : Waist) :
    ∃ q : ℍ, q∈interior (CoreCover.coreDomain (sourceParabolicAtWaist s.val s.property).val.group) ∧
      q.re=0 := by
  let w := 2*Real.cosh (s.val/4)
  have hw : 0<w := by linarith [source_waist_parameter_gt_two s.val s.property]
  obtain ⟨e,E,he,heE,_,_,_,hcore⟩ := first_cusp_compact_band_in_core_interior s
  have hsinh : 0<Real.sinh e := Real.sinh_pos_iff.mpr he
  have hm : Real.sinh e≤Real.sinh E := Real.sinh_le_sinh.mpr heE.le
  have hLog : cuspCutHeight 1 E≤cuspCutHeight 1 e := by
    unfold cuspCutHeight
    simp only [abs_one]
    have hPos : 0<Real.sinh E := Real.sinh_pos_iff.mpr (he.trans heE)
    apply Real.log_le_log (div_pos (by norm_num) (mul_pos (by norm_num) hPos))
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left hm (by norm_num))
  let u := horizontalCoordinates.symm (0,cuspCutHeight 1 E)
  let q := firstCuspFrame w • u
  refine ⟨q,hcore ⟨(0,cuspCutHeight 1 E),⟨⟨le_rfl,by norm_num⟩,⟨le_rfl,hLog⟩⟩,rfl⟩,?_⟩
  change (firstCuspFrame w • u).re=0
  have hh := congrArg Complex.re (firstCuspFrame_action w hw u)
  simp only [coe_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  rw [hh]
  change w*0=0
  ring

/-- Both actual supporting circular walls have the orientation given in the
paper. The second wall is the true horizontal deck translate of the first. -/
theorem actual_core_exterior_funnel_circles (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) (x : Fin 1→ℝ) (hx : ∀ i,0<x i)
    (rho : MarkedRepresentation P (carrierBoundaryLengths 2 x))
    (z : ℍ) (hz : z∈CoreCover.coreDomain (sourceParabolicAtWaist (x 0) (hx 0)).val.group) :
    let w := 2*Real.cosh (x 0/4)
    w^2/4-1≤(z.re-w/2)^2+z.im^2 ∧ w^2/4-1≤(z.re+w/2)^2+z.im^2 := by
  let s : Waist := ⟨x 0,hx 0⟩
  let w := 2*Real.cosh (s.val/4)
  let Λ := sourceParabolicAtWaist s.val s.property
  let C := CoreCover.coreDomain Λ.val.group
  have hw : 2<w := source_waist_parameter_gt_two s.val s.property
  have hAxis := actual_AB_core_frontier R P pants x hx rho
  rw [actual_AB_axis_semicircle w hw] at hAxis
  obtain ⟨q,hq,hqR⟩ := actual_core_contains_interior_vertical_point s
  have hSide := semicircle_exterior_of_core_convexity C (CoreCover.coreDomain_convex _) w hw
    hAxis q hq hqR
  have hInv := lift_core_invariant Λ (literalWaistLift s)
  let a := originalAElement w
  have hza : parabolicA w • z∈C := hInv a z hz
  have hT := hSide (parabolicA w • z) hza
  have hCo := parabolicA_coe_smul w z
  have hre : (parabolicA w • z).re=z.re+w := by
    simpa only [Complex.add_re,Complex.ofReal_re,coe_re] using congrArg Complex.re hCo
  have him : (parabolicA w • z).im=z.im := by
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero,coe_im] using congrArg Complex.im hCo
  rw [hre,him,show z.re+w-w/2=z.re+w/2 by ring] at hT
  exact ⟨hSide z hz,hT⟩

end WP.V5.Spectral.HeckeIndexTwoProof
