import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReflectionWaistOrbit
import Papers.WP.Proof.Spectral.Hecke.Group.FunnelAxisSemicircle
import Papers.WP.Proof.Spectral.Funnel.PingPong.SourceFunnelGroup
import Papers.WP.Proof.Geometry.ActualPantsGeneratingPair.Hyperbolic
import Papers.WP.Proof.Geometry.InvariantConvexDomainAxes
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity
import Papers.WP.Proof.Local.CoreCover.CoreHull
import Papers.WP.Proof.Spectral.Targets.HeckeModelIntensity
import Papers.WP.Proof.Geometry.KleinGeodesics

/-! The actual convex core of every positive literal source has the marked
third generator's geodesic among its physical frontier walls. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Stage1.PantsGeneratingPair
open WP.V5.Spectral.SchulzeReflection WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.HeckeIndexTwoProof WP.V5.Spectral.FunnelCuffProof
open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification FiniteCut
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet

private theorem reflectionWaistExterior_isClosed (s : ℝ) :
    IsClosed (reflectionWaistExterior s) :=
  isClosed_le continuous_const (by fun_prop)

private theorem reflectionWaistExterior_geodesicallyConvex (s : ℝ) (hs : 0 < s) :
    GeodesicallyConvex (reflectionWaistExterior s) := by
  let R := Real.sqrt (1 - 2 * radius s)
  have hR : R^2 = 1 - 2 * radius s := Real.sq_sqrt (by linarith [radius_lt_half s hs])
  let f : ℂ →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ ℂ (2 - R^2) +
    R^2 • Complex.imCLM.toContinuousAffineMap - (2 : ℝ) • Complex.reCLM.toContinuousAffineMap
  have hForm (w : ℂ) : f w = kleinCircleForm 1 R w := by
    change (2 - R^2) + R^2 * w.im - 2 * w.re = _
    unfold kleinCircleForm
    ring
  have he : reflectionWaistExterior s = klein ⁻¹' (f ⁻¹' Ici 0) := by
    ext z
    change 1 - 2 * radius s ≤ (z.re - 1)^2 + z.im^2 ↔ 0 ≤ f (klein z)
    rw [hForm,kleinCircleForm_nonneg_iff,hR]
  have hRange : range klein = ball (0 : ℂ) 1 := by
    ext w
    constructor
    · rintro ⟨z,rfl⟩
      simpa only [mem_ball,dist_zero_right] using klein_norm_lt_one z
    · intro hw
      obtain ⟨z,hz⟩ := kleinHomeomorph.surjective ⟨w,hw⟩
      exact ⟨z,congrArg Subtype.val hz⟩
  apply geodesicallyConvex_of_klein_convex
  rw [he,image_preimage_eq_inter_range,hRange]
  exact ((convex_Ici (0 : ℝ)).affine_preimage f.toAffineMap).inter (convex_ball _ _)

private theorem reflectionWaistExterior_not_mem_interior (s : ℝ) (z : ℍ)
    (hz : (z.re - 1) ^ 2 + z.im ^ 2 = 1 - 2 * radius s) :
    z ∉ interior (reflectionWaistExterior s) := by
  let a (t : ℝ) : ℍ := ⟨⟨z.re,z.im * Real.exp t⟩,mul_pos z.im_pos (Real.exp_pos t)⟩
  have ha : Continuous a := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    have hEq : (fun t : ℝ => (a t : ℂ)) =
        (fun t : ℝ => (z.re : ℂ) + ((z.im * Real.exp t : ℝ) : ℂ) * Complex.I) := by
      funext t
      apply Complex.ext
      · simp only [a,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
          Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
      · simp only [a,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
          Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero,zero_add]
    change Continuous (fun t : ℝ => (a t : ℂ))
    rw [hEq]
    fun_prop
  have h0 : (0 : ℝ) ∈ closure (Iio 0) := by
    rw [closure_Iio]
    exact self_mem_Iic
  have hNear := mem_closure_image ha.continuousAt h0
  have he : a 0 = z := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · rfl
    · change z.im * Real.exp 0 = z.im
      rw [Real.exp_zero,mul_one]
  rw [he] at hNear
  rw [← mem_compl_iff,← closure_compl]
  apply closure_mono (t := (reflectionWaistExterior s)ᶜ) ?_ hNear
  rintro _ ⟨t,ht,rfl⟩
  change ¬ 1 - 2 * radius s ≤ (z.re - 1)^2 + (z.im * Real.exp t)^2
  have ht' : Real.exp t < 1 := Real.exp_lt_one_iff.mpr ht
  have hIm : z.im * Real.exp t < z.im := mul_lt_of_lt_one_right z.im_pos ht'
  have hSq := (sq_lt_sq₀ (mul_pos z.im_pos (Real.exp_pos t)).le z.im_pos.le).mpr hIm
  linarith

private theorem original_source_orbit_in_reflection_exterior (s : Waist) :
    let G := (sourceParabolicAtWaist s.val s.property).val.group
    ∃ p : ℍ, ∀ g : G, scaling s.val • ((g : PSL2) • p) ∈ reflectionWaistExterior s.val := by
  obtain ⟨p,hp⟩ := exists_normalized_source_orbit_inside_actual_waist_exterior s.val s.property
  let P := scaling s.val
  let w := rho s.val
  dsimp only
  refine ⟨P⁻¹ • p,?_⟩
  rintro ⟨g,hg⟩
  change g ∈ (sourcePSLHom w).range at hg
  obtain ⟨j,rfl⟩ := hg
  let A := sourceHom w j
  have hA : A ∈ twoParabolicSLGroup w := by
    change A ∈ Subgroup.closure {parabolicA w,parabolicB w}
    rw [← sourceHom_range]
    exact ⟨j,rfl⟩
  have hP : P * A * P⁻¹ ∈ normalizedGroup s.val := by
    rw [← actual_group_conjugate]
    exact ⟨A,hA,rfl⟩
  have hPN : Matrix.SpecialLinearGroup.toGL (P * A * P⁻¹) ∈
      WP.V5.Spectral.SchulzeReflection.sourceGroup s.val := by
    rw [← normalized_group_eq_source]
    exact ⟨_,hP,rfl⟩
  have h := hp _ hPN
  rw [gl_SL_action,mul_smul,mul_smul] at h
  exact h

private theorem original_core_inside_reflection_waist_exterior (s : Waist) :
    let G := (sourceParabolicAtWaist s.val s.property).val.group
    ∀ z ∈ coreDomain G, scaling s.val • z ∈ reflectionWaistExterior s.val := by
  dsimp only
  let G := (sourceParabolicAtWaist s.val s.property).val.group
  let P := scaling s.val
  let S := reflectionWaistExterior s.val
  let D : Set ℍ := ⋂ g : G, {z : ℍ | P • ((g : PSL2) • z) ∈ S}
  have hClosed : IsClosed D := isClosed_iInter (fun g =>
    (reflectionWaistExterior_isClosed s.val).preimage
      ((continuous_const_smul P).comp (continuous_const_smul (g : PSL2))))
  have hConvex : GeodesicallyConvex D := by
    intro a ha t u ht hu r hr
    rw [mem_iInter] at ht hu ⊢
    intro g
    obtain ⟨M,hM⟩ := QuotientGroup.mk_surjective (g : PSL2)
    have hS := geodesicallyConvex_smul_preimage S
      (reflectionWaistExterior_geodesicallyConvex s.val s.property) (P * M)
    change P • ((g : PSL2) • a r) ∈ S
    rw [← hM]
    change P • (M • a r) ∈ S
    rw [← mul_smul]
    apply hS a ha t u _ _ r hr
    · have h := ht g
      change P • ((g : PSL2) • a t) ∈ S at h
      rw [← hM] at h
      exact (show (P * M) • a t ∈ S from (mul_smul P M (a t)).symm ▸ h)
    · have h := hu g
      change P • ((g : PSL2) • a u) ∈ S at h
      rw [← hM] at h
      exact (show (P * M) • a u ∈ S from (mul_smul P M (a u)).symm ▸ h)
  obtain ⟨p,hp⟩ := original_source_orbit_in_reflection_exterior s
  have hNonempty : D.Nonempty := ⟨p,mem_iInter.mpr hp⟩
  have hInv : ∀ g : G, ∀ z ∈ D, (g : PSL2) • z ∈ D := by
    intro g z hz
    rw [mem_iInter] at hz ⊢
    intro a
    change P • ((a : PSL2) • ((g : PSL2) • z)) ∈ S
    rw [← mul_smul]
    exact hz (a * g)
  have hSub := coreDomain_subset_invariant_convex G D hClosed hConvex hNonempty hInv
  intro z hz
  have h := (mem_iInter.mp (hSub hz)) 1
  change P • (((1 : G) : PSL2) • z) ∈ S at h
  simpa only [Subgroup.coe_one,one_smul] using h

/-- Every original core lift lies on the closed retained side of the
literal marked waist circle in its normalized reflection coordinates. -/
theorem literal_core_inside_reflection_waist_exterior (s : Waist) :
    let G := (sourceParabolicAtWaist s.val s.property).val.group
    ∀ z ∈ coreDomain G, scaling s.val • z ∈ reflectionWaistExterior s.val :=
  original_core_inside_reflection_waist_exterior s

private theorem scaling_complex_action (s : ℝ) (z : ℍ) :
    ((scaling s • z : ℍ) : ℂ) = ((2 / rho s : ℝ) : ℂ) * (z : ℂ) := by
  let r := Real.sqrt (2 / rho s)
  have hrpos : 0 < 2 / rho s := div_pos (by norm_num) (rho_pos s)
  have hsq : r^2 = 2 / rho s := Real.sq_sqrt hrpos.le
  have h := UpperHalfPlane.coe_specialLinearGroup_apply (scaling s) z
  change ((scaling s • z : ℍ) : ℂ) = ((r : ℂ) * (z : ℂ) + 0) /
    (0 * (z : ℂ) + ((r⁻¹ : ℝ) : ℂ)) at h
  rw [add_zero,zero_mul,zero_add,Complex.ofReal_inv,div_inv_eq_mul] at h
  rw [h,← hsq,Complex.ofReal_pow]
  ring

/-- For every positive waist, the literal marked third geodesic is on the
actual convex hull frontier. The proof uses the exact reflected source group. -/
theorem literal_waist_actual_core_frontier (s : Waist) :
    axisSet (QuotientGroup.mk (generatingWord (2 * Real.cosh (s.val / 4)) 1) : PSL2) ⊆
      frontier (coreDomain (sourceParabolicAtWaist s.val s.property).val.group) := by
  let G := (sourceParabolicAtWaist s.val s.property).val.group
  let P := scaling s.val
  let w := rho s.val
  let A := generatingWord w 1
  let g : PSL2 := QuotientGroup.mk A
  have hW : 2 < w := source_waist_parameter_gt_two s.val s.property
  have hA : 2 < |Matrix.trace A.val| := generating_word_hyperbolic w hW 1 le_rfl
  have hAx := (isAxial_mk_iff A).mpr hA
  have hIn := (actual_generating_word_primitive w hW 1).1
  intro z hz
  have hZ : z ∈ coreDomain G := axisSet_subset_core G g hIn hAx hz
  refine ⟨subset_closure hZ,?_⟩
  intro hInt
  have hDisk : (z.re - w / 2)^2 + z.im^2 = w^2 / 4 - 1 := by
    have hz' : z ∈ axisSet (QuotientGroup.mk (parabolicA w * parabolicB w) : PSL2) := by
      change z ∈ axisSet g at hz
      simpa only [g,A,generatingWord,pow_one] using hz
    rwa [actual_AB_axis_semicircle w hW] at hz'
  let k := 2 / w
  have hK : k * w = 2 := div_mul_cancel₀ _ (rho_pos s.val).ne'
  have hAct := scaling_complex_action s.val z
  have hRe : (P • z).re = k * z.re := by
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      UpperHalfPlane.coe_re] using congrArg Complex.re hAct
  have hIm : (P • z).im = k * z.im := by
    simpa only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      UpperHalfPlane.coe_im] using congrArg Complex.im hAct
  have hX : (P • z).re - 1 = k * (z.re - w / 2) := by
    rw [hRe]
    linarith only [hK,mul_sub k z.re (w / 2),mul_div_assoc k w 2]
  have hCircle : ((P • z).re - 1)^2 + (P • z).im^2 = 1 - 2 * radius s.val := by
    rw [hX,hIm]
    calc
      _ = k^2 * ((z.re - w / 2)^2 + z.im^2) := by ring
      _ = k^2 * (w^2 / 4 - 1) := by rw [hDisk]
      _ = 1 - 2 * radius s.val := by
        dsimp only [k,radius,w]
        field_simp [(rho_pos s.val).ne']
        ring
  have hExterior : coreDomain G ⊆ (fun z : ℍ => P • z) ⁻¹' reflectionWaistExterior s.val :=
    original_core_inside_reflection_waist_exterior s
  have hMove := interior_mono hExterior hInt
  have hInterior := (Homeomorph.smul P : ℍ ≃ₜ ℍ).preimage_interior (reflectionWaistExterior s.val)
  have h : P • z ∈ interior (reflectionWaistExterior s.val) := by
    change z ∈ interior ((Homeomorph.smul P : ℍ ≃ₜ ℍ) ⁻¹' reflectionWaistExterior s.val) at hMove
    rwa [← hInterior] at hMove
  exact reflectionWaistExterior_not_mem_interior s.val _ hCircle h

end WP.V5.Spectral.SchulzeExact
