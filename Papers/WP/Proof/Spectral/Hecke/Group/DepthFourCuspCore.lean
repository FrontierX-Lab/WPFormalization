import Papers.WP.Proof.Spectral.Hecke.Group.CoreFunnelExteriors
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.ProjectedPeriodBand
import Papers.WP.Proof.Spectral.Funnel.PairNormalization.ParabolicPartnerNormalization

/-! The original fixed observation band is contained in the same actual
core. The deep cusp tail is extended downwards by explicit convexity
between two deck translates of the literal boundary axis. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.HeckeIndexTwoProof

open Set UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.BasedCarrier
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.MarkedTwoCuspProof WP.V5.Spectral.NativeCorePI1Proof
open WP.V5.Spectral.ParabolicPairProof
open WP.V5.Stage1.FunnelSmoothFamily WP.V5.Stage1.CuspFourier
open WP.V5.Stage1.ParabolicCoreTailClassical WP.V5.Stage1.MovingObservation
open WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups

private theorem rep_between_equal_radius_points (C : Set ℍ) (hC : GeodesicallyConvex C)
    (w r : ℝ) (hw : 0 < w) (hr : 0 < r)
    (h₁ : (⟨⟨w/2,r⟩,hr⟩ : ℍ)∈C) (h₂ : (⟨⟨-(w/2),r⟩,hr⟩ : ℍ)∈C)
    (x : ℝ) (hx : |x|≤w/2) :
    ∃ z∈C, z.re=x ∧ z.im^2=(w/2)^2+r^2-x^2 := by
  let K := (w/2)^2+r^2
  have hx₂ : x^2≤(w/2)^2 := by
    have h := (sq_le_sq₀ (abs_nonneg x) (by positivity : 0≤w/2)).mpr hx
    rwa [sq_abs] at h
  let y := Real.sqrt (K-x^2)
  have hy₀ : 0 < K-x^2 := by dsimp only [K]; linarith [sq_pos_of_pos hr]
  have hy : 0 < y := Real.sqrt_pos.mpr hy₀
  have hy₂ : y^2=K-x^2 := Real.sq_sqrt hy₀.le
  let z : ℍ := ⟨⟨x,y⟩,hy⟩
  let p : ℍ := ⟨⟨w/2,r⟩,hr⟩
  let q : ℍ := ⟨⟨-(w/2),r⟩,hr⟩
  let a := (x+w/2)/w
  let b := (w/2-x)/w
  have ha : 0≤a := div_nonneg (by linarith [(abs_le.mp hx).1]) hw.le
  have hb : 0≤b := div_nonneg (by linarith [(abs_le.mp hx).2]) hw.le
  have hab : a+b=1 := by dsimp only [a,b]; field_simp; ring
  have hP : p.re^2+p.im^2=K := rfl
  have hQ : q.re^2+q.im^2=K := by change (-(w/2))^2+r^2=K; unfold K; ring
  have hZ : z.re^2+z.im^2=K := by change x^2+y^2=K; linarith
  have hKr (p : ℍ) (hp : p.re^2+p.im^2=K) : (klein p).re=2*p.re/(K+1) := by
    change 2*p.re/(p.re^2+p.im^2+1)=_
    rw [hp]
  have hKi (p : ℍ) (hp : p.re^2+p.im^2=K) : (klein p).im=(K-1)/(K+1) := by
    change (p.re^2+p.im^2-1)/(p.re^2+p.im^2+1)=_
    rw [hp]
  have he : a • klein p+b • klein q=klein z := by
    apply Complex.ext
    · simp only [Complex.add_re,Complex.smul_re,smul_eq_mul,hKr p hP,hKr q hQ,hKr z hZ]
      change a*(2*(w/2)/(K+1))+b*(2*(-(w/2))/(K+1))=2*x/(K+1)
      have hK : K+1≠0 := by unfold K; positivity
      dsimp only [a,b]
      field_simp
      ring
    · simp only [Complex.add_im,Complex.smul_im,smul_eq_mul,hKi p hP,hKi q hQ,hKi z hZ]
      rw [←add_mul,hab,one_mul]
  have hm := (convex_klein_image C hC) (mem_image_of_mem klein h₁) (mem_image_of_mem klein h₂) ha hb hab
  rw [he] at hm
  exact ⟨z,(klein_injective.mem_set_image).mp hm,rfl,hy₂⟩

private theorem vertical_axis_of_real (x : ℝ) (p : ℍ) (hp : p.re=x) :
    parabolicA x • axis (Real.log p.im)=p := by
  apply UpperHalfPlane.ext
  rw [parabolicA_coe_smul]
  apply Complex.ext
  · change 0+x=p.re
    linarith
  · change Real.exp (Real.log p.im)+0=p.im
    rw [Real.exp_log p.im_pos,add_zero]

/-- The literal first-cusp model annulus with heights 4 to 4e is already
inside the closed actual core, so the outer funnel cutoff fixes it. -/
theorem actual_first_depth_four_annulus_subset_core
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) (x : Fin 1→ℝ) (hx : ∀ i,0<x i)
    (rho : MarkedRepresentation P (carrierBoundaryLengths 2 x)) :
    let w := 2*Real.cosh (x 0/4)
    let Γ := actualFunnelGroup ⟨x 0,hx 0⟩
    physicalCuspAnnulus Γ (firstCuspFrame w) 4 (4*Real.exp 1) ⊆
      imageDomain Γ (CoreCover.coreDomain (sourceParabolicAtWaist (x 0) (hx 0)).val.group) := by
  dsimp only
  let s : Waist := ⟨x 0,hx 0⟩
  let w := 2*Real.cosh (s.val/4)
  let Γ := actualFunnelGroup s
  let Λ := sourceParabolicAtWaist s.val s.property
  let C := CoreCover.coreDomain Λ.val.group
  let F := firstCuspFrame w
  let γ := originalAElement w
  have hw₂ : 2 < w := source_waist_parameter_gt_two s.val s.property
  have hw₀ : 0 < w := by linarith
  have hp := originalA_primitive_parabolic w hw₂
  have hInv := lift_core_invariant Λ (literalWaistLift s)
  have hCv := CoreCover.coreDomain_convex Λ.val.group
  obtain ⟨Y,hY,hTail⟩ := actual_parabolic_tail_in_core Λ (literalWaistLift s)
    (sourceParabolicAtWaist_fg s.val s.property) (sourceParabolicAtWaist_noncyclic s.val s.property)
    γ hp.1 hp.2.1 F 1 (by norm_num) (Or.inl (firstCuspFrame_period_one w hw₀))
  let r := Real.sqrt (w^2/4-1)
  have hr₀ : 0 < w^2/4-1 := by nlinarith [sq_nonneg (w-2)]
  have hr : 0 < r := Real.sqrt_pos.mpr hr₀
  have hr₂ : r^2=w^2/4-1 := Real.sq_sqrt hr₀.le
  let p : ℍ := ⟨⟨w/2,r⟩,hr⟩
  let q : ℍ := ⟨⟨-(w/2),r⟩,hr⟩
  have hpC : p∈C := by
    apply (CoreCover.coreDomain_closed _).frontier_subset
    apply actual_AB_core_frontier R P pants x hx rho
    rw [actual_AB_axis_semicircle w hw₂]
    change (w/2-w/2)^2+r^2=w^2/4-1
    simp [hr₂]
  have hqC : q∈C := by
    have hh : parabolicA (-w) • p∈C := by
      rw [←parabolicA_inv]
      exact hInv (γ⁻¹) p hpC
    have he : parabolicA (-w) • p=q := by
      apply UpperHalfPlane.ext
      rw [parabolicA_coe_smul]
      apply Complex.ext
      · change w/2+(-w)=-(w/2)
        ring
      · change r+0=r
        ring
    exact he ▸ hh
  have hCentered (z : ℍ) (hz : |z.re|≤w/2) (hZ : 4*w≤z.im) : z∈C := by
    obtain ⟨u,hu,huX,huY⟩ := rep_between_equal_radius_points C hCv w r hw₀ hr hpC hqC z.re hz
    have huLess : u.im≤z.im := by
      have hW : u.im≤w := by
        apply (sq_le_sq₀ u.im_pos.le hw₀.le).mp
        rw [huY,hr₂]
        nlinarith [sq_nonneg z.re]
      exact hW.trans (by linarith)
    let U : ℍ := ⟨⟨z.re/w,Y+z.im/w+1⟩,by positivity⟩
    let v := F • U
    have hv : v∈C := hTail U (by change Y<Y+z.im/w+1; linarith [div_pos z.im_pos hw₀])
    have he := firstCuspFrame_action w hw₀ U
    have hvX : v.re=z.re := by
      have hh := congrArg Complex.re he
      change v.re=w*(z.re/w)-0*U.im at hh
      rw [hh,zero_mul,sub_zero,mul_div_cancel₀ _ hw₀.ne']
    have hvY : z.im≤v.im := by
      have hh := congrArg Complex.im he
      change v.im=w*(Y+z.im/w+1)+0*U.re at hh
      rw [hh,zero_mul,add_zero,mul_add,mul_add,mul_div_cancel₀ _ hw₀.ne']
      nlinarith [mul_nonneg hw₀.le hY.le]
    let a (t : ℝ) := parabolicA z.re • axis t
    have hi : Isometry a := (isometry_smul ℍ _).comp isometry_axis
    have hU : a (Real.log u.im)=u := vertical_axis_of_real z.re u huX
    have hV : a (Real.log v.im)=v := vertical_axis_of_real z.re v hvX
    have hZ' : a (Real.log z.im)=z := vertical_axis_of_real z.re z rfl
    have h₁ := Real.log_le_log u.im_pos huLess
    have h₂ := Real.log_le_log z.im_pos hvY
    have ht : Real.log z.im∈uIcc (Real.log u.im) (Real.log v.im) := by
      rw [uIcc_of_le (h₁.trans h₂)]
      exact ⟨h₁,h₂⟩
    exact hZ' ▸ hCv a hi _ _ (hU.symm ▸ hu) (hV.symm ▸ hv) _ ht
  rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
  let z := F • u
  have he := firstCuspFrame_action w hw₀ u
  have hxZ : z.re=w*u.re := by
    simpa only [coe_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using congrArg Complex.re he
  have hyZ : z.im=w*u.im := by
    simpa only [coe_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] using congrArg Complex.im he
  have hy : 4*w≤z.im := by rw [hyZ,mul_comm 4]; exact mul_le_mul_of_nonneg_left hu.2.1 hw₀.le
  have hXlo : 0≤z.re := hxZ.symm ▸ mul_nonneg hw₀.le hu.1.1
  have hXhi : z.re≤w := by rw [hxZ]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hu.1.2.le hw₀.le
  refine ⟨z,?_,rfl⟩
  by_cases hz : z.re≤w/2
  · exact hCentered z (by rwa [abs_of_nonneg hXlo]) hy
  · let z' := (parabolicA (-w)) • z
    have hT := parabolicA_coe_smul (-w) z
    have hX' : z'.re=z.re-w := by
      simpa only [coe_re,Complex.add_re,Complex.ofReal_re,sub_eq_add_neg] using congrArg Complex.re hT
    have hY' : z'.im=z.im := by
      simpa only [coe_im,Complex.add_im,Complex.ofReal_im,add_zero] using congrArg Complex.im hT
    have hzC := hCentered z' (abs_le.mpr (by rw [hX']; constructor <;> linarith)) (hY'.symm ▸ hy)
    have hh := hInv γ z' hzC
    change parabolicA w • (parabolicA (-w) • z)∈C at hh
    rwa [←parabolicA_inv,smul_inv_smul] at hh

end WP.V5.Spectral.HeckeIndexTwoProof
