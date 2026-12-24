import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.ConvexPatch
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.AnnulusTransport
import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.PeriodBandImage
import Papers.WP.Proof.Geometry.ParabolicFrame

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.IsometricTransplant
open Set Filter WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Stage1.MovingObservation
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open scoped UpperHalfPlane MatrixGroups _root_.Topology

/-- Both annulus boundaries are retained in the common local Möbius lift. -/
private theorem local_hyperbolic_lift_on_closed_band (Γ Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    {U : Set (ActualPDE.Surface Γ)} {V : Set (ActualPDE.Surface Δ)}
    (e : U ≃ₜ V) (he : LocalHyperbolicInverse Γ Δ e) (P : SL(2,ℝ))
    (a b : ℝ) (hab : a < b)
    (hU : ∀ z : ℍ, (horizontalCoordinates z).2 ∈ Icc a b →
      OrbitSurface.projection Γ (P • z) ∈ U) :
    ∃ E : ℍ ≃ᵢ ℍ, ∀ z : ℍ, ∀ hz : (horizontalCoordinates z).2 ∈ Icc a b,
      (e ⟨OrbitSurface.projection Γ (P • z), hU z hz⟩).val =
        OrbitSurface.projection Δ (E z) := by
  let D : Set ℂ := Complex.im ⁻¹' Ioo (Real.exp a) (Real.exp b)
  have hD : IsOpen D := isOpen_Ioo.preimage Complex.continuous_im
  have hconv : Convex ℝ D := (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap
  have hDne : D.Nonempty := by
    obtain ⟨r,hr⟩ := exists_between (Real.exp_lt_exp.mpr hab)
    refine ⟨(⟨0,r⟩ : ℂ), hr⟩
  have hpos (z : ℂ) (hz : z ∈ D) : 0 < z.im := (Real.exp_pos a).trans hz.1
  have hLog (z : D) : (horizontalCoordinates (⟨z.val,hpos z z.property⟩ : ℍ)).2 ∈ Ioo a b :=
    ⟨(Real.lt_log_iff_exp_lt (hpos z z.property)).mpr z.property.1,
      (Real.log_lt_iff_lt_exp (hpos z z.property)).mpr z.property.2⟩
  obtain ⟨E,hE⟩ := local_hyperbolic_lift_on_convex_patch Γ Δ e he P D hD hconv hDne hpos
    (fun z => hU _ (Ioo_subset_Icc_self (hLog z)))
  refine ⟨E,?_⟩
  intro z hz
  let w (s : Icc a b) : ℍ := horizontalCoordinates.symm (z.re,s.val)
  have hw : Continuous w := horizontalCoordinates.symm.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  have hw_mem (s : Icc a b) : (horizontalCoordinates (w s)).2 ∈ Icc a b := by
    simp only [w, Homeomorph.apply_symm_apply]
    exact s.property
  let src (s : Icc a b) : U := ⟨OrbitSurface.projection Γ (P • w s),hU (w s) (hw_mem s)⟩
  have hsrc : Continuous src :=
    ((OrbitSurface.continuous_projection Γ).comp ((continuous_const_smul P).comp hw)).subtype_mk _
  let fs (s : Icc a b) : OrbitSurface Δ := (e (src s)).val
  let ft (s : Icc a b) : OrbitSurface Δ := OrbitSurface.projection Δ (E (w s))
  have hfs : Continuous fs := continuous_subtype_val.comp (e.continuous.comp hsrc)
  have hft : Continuous ft := (OrbitSurface.continuous_projection Δ).comp (E.continuous.comp hw)
  have hint : EqOn fs ft (Subtype.val ⁻¹' Ioo a b) := by
    intro s hs
    have hsz : (horizontalCoordinates (w s)).2 = s.val := by simp [w]
    have hq : ((w s : ℍ) : ℂ) ∈ D := by
      change (Real.exp a < (w s).im ∧ (w s).im < Real.exp b)
      change Real.log (w s).im = s.val at hsz
      exact ⟨(Real.lt_log_iff_exp_lt (w s).im_pos).mp (hsz ▸ hs.1),
        (Real.log_lt_iff_lt_exp (w s).im_pos).mp (hsz ▸ hs.2)⟩
    exact hE ⟨(w s : ℂ), hq⟩
  let s₀ : Icc a b := ⟨(horizontalCoordinates z).2,hz⟩
  have hs₀ : s₀ ∈ closure (Subtype.val ⁻¹' Ioo a b) := by
    rw [closure_subtype]
    change s₀.val ∈ closure ((Subtype.val : Icc a b → ℝ) '' (Subtype.val ⁻¹' Ioo a b))
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr Ioo_subset_Icc_self, closure_Ioo hab.ne]
    exact hz
  have hz' : w s₀ = z := horizontalCoordinates.symm_apply_apply z
  simpa only [fs,ft,src,hz'] using (hint.closure hfs hft) hs₀

/-- A real special linear map which acts as a unit horizontal shift on a
full nonempty height interval is its signed unit unipotent. -/
private theorem signed_unit_of_height_strip_action (A : SL(2,ℝ)) (a b : ℝ) (hab : a < b)
    (hA : ∀ z : ℍ, (horizontalCoordinates z).2 ∈ Icc a b → A • z = (1:ℝ) +ᵥ z) :
    A = unipotent 1 ∨ A = -unipotent 1 := by
  have heq (s : ℝ) (hs : s ∈ Icc a b) :
      A 0 1 = A 1 1 - A 1 0 * (Real.exp s)^2 ∧ A 0 0 = A 1 0 + A 1 1 := by
    let z := horizontalCoordinates.symm (0,s)
    have hz : (horizontalCoordinates z).2 ∈ Icc a b := by simpa [z] using hs
    have hzero : z.re = 0 := rfl
    have him : z.im = Real.exp s := rfl
    have h := congrArg UpperHalfPlane.coe (hA z hz)
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_vadd] at h
    have hd : (A 1 0 : ℂ) * (z : ℂ) + (A 1 1 : ℂ) ≠ 0 :=
      UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ A) z
    have h' := (div_eq_iff hd).mp h
    have hr := congrArg Complex.re h'
    have hi := congrArg Complex.im h'
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hzero, him] at hr hi
    constructor
    · linear_combination hr
    · have hmul : A 0 0 * Real.exp s = (A 1 0 + A 1 1) * Real.exp s := by
        linear_combination hi
      exact mul_right_cancel₀ (Real.exp_pos s).ne' hmul
  obtain ⟨ha,he⟩ := heq a ⟨le_rfl,hab.le⟩
  obtain ⟨hb,_⟩ := heq b ⟨hab.le,le_rfl⟩
  have hexp : (Real.exp a)^2 < (Real.exp b)^2 :=
    pow_lt_pow_left₀ (Real.exp_lt_exp.mpr hab) (Real.exp_pos a).le (by norm_num)
  have h10 : A 1 0 = 0 := by
    have hzero : A 1 0 * ((Real.exp b)^2 - (Real.exp a)^2) = 0 := by
      linear_combination hb - ha
    exact (mul_eq_zero.mp hzero).resolve_right (sub_pos.mpr hexp).ne'
  have h00 : A 0 0 = A 1 1 := by simpa only [h10,zero_add] using he
  have h01 : A 0 1 = A 1 1 := by simpa only [h10,zero_mul,sub_zero] using ha
  have hsign : A 1 1 = 1 ∨ A 1 1 = -1 := by
    have hd := A.det_coe
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero, h00] at hd
    have hp : (A 1 1 - 1) * (A 1 1 + 1) = 0 := by linear_combination hd
    exact (mul_eq_zero.mp hp).imp (fun h => by linarith) (fun h => by linarith)
  rcases hsign with h | h
  · left
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipotent,h,h00,h01,h10]
  · right
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unipotent,h,h00,h01,h10]

private def orientedPoint (reflect : Bool) (z : ℍ) : ℍ :=
  if reflect then UpperHalfPlane.J • z else z

private theorem orientedPoint_involutive (reflect : Bool) (z : ℍ) :
    orientedPoint reflect (orientedPoint reflect z) = z := by
  cases reflect
  · rfl
  · change UpperHalfPlane.J • (UpperHalfPlane.J • z) = z
    rw [smul_smul, ←pow_two, UpperHalfPlane.J_sq, one_smul]

private theorem orientedPoint_height (reflect : Bool) (z : ℍ) :
    (horizontalCoordinates (orientedPoint reflect z)).2 = (horizontalCoordinates z).2 := by
  cases reflect
  · rfl
  · change Real.log (UpperHalfPlane.J • z).im = Real.log z.im
    congr 1
    change ((UpperHalfPlane.J • z : ℍ) : ℂ).im = (z:ℂ).im
    rw [UpperHalfPlane.coe_J_smul, Complex.neg_im, Complex.conj_im, neg_neg]

private theorem orientedPoint_vadd (reflect : Bool) (q : ℝ) (z : ℍ) :
    orientedPoint reflect (q +ᵥ z) = (if reflect then -q else q) +ᵥ orientedPoint reflect z := by
  cases reflect
  · rfl
  · apply UpperHalfPlane.coe_injective
    change ((UpperHalfPlane.J • (q +ᵥ z) : ℍ) : ℂ) = ((-q +ᵥ (UpperHalfPlane.J • z) : ℍ) : ℂ)
    simp only [UpperHalfPlane.coe_J_smul, UpperHalfPlane.coe_vadd, map_add, Complex.ofReal_neg, Complex.conj_ofReal]
    ring

private theorem mem_actual_period_band_of_height (Γ : Subgroup SL(2,ℝ))
    (γ : Γ) (P : SL(2,ℝ)) (hP : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (a b : ℝ) (z : ℍ) (hz : (horizontalCoordinates z).2 ∈ Icc a b) :
    OrbitSurface.projection Γ (P • z) ∈ actualCuspBand Γ γ P 1 hP a b := by
  refine ⟨(((horizontalCoordinates z).1 : AddCircle (1:ℝ)),(horizontalCoordinates z).2),⟨mem_univ _,hz⟩,?_⟩
  rw [actualCylinderInclusion_framed, Prod.mk.eta, horizontalCoordinates.symm_apply_apply]

/-- The image of an original deep compact observation annulus under any
actual local isometric marking is a primitive
period-one target cusp band, including both physical height boundaries, in either orientation. -/
theorem transported_actual_cusp_band_primitive (Γ Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    {U : Set (ActualPDE.Surface Γ)} {V : Set (ActualPDE.Surface Δ)}
    (e : U ≃ₜ V) (he : LocalHyperbolicInverse Γ Δ e)
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2,ℝ))
    (hP : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1)
    (a b : ℝ) (hab : a < b) (ha : cuspCutHeight 1 (1/4) < a)
    (hU : actualCuspBand Γ γ P 1 hP a b ⊆ U) :
    ∃ (δ : Δ), δ ∈ primitiveParabolics Δ ∧ ∃ (Q : SL(2,ℝ))
      (hQ : inFrame Q δ = unipotent 1 ∨ inFrame Q δ = -unipotent 1),
      transportedSet e (actualCuspBand Γ γ P 1 hP a b) = actualCuspBand Δ δ Q 1 hQ a b := by
  let hs := mem_actual_period_band_of_height Γ γ P hP a b
  obtain ⟨E,hE⟩ := local_hyperbolic_lift_on_closed_band Γ Δ e he P a b hab (fun z hz => hU (hs z hz))
  obtain ⟨Q,hEQ⟩ := hyperbolic_isometry_eq_SL_or_reflection E E.isometry
  obtain ⟨reflect,hReflect⟩ : ∃ r : Bool, ∀ z, E (orientedPoint r z) = Q • z := by
    rcases hEQ with hd | hd
    · exact ⟨false,hd⟩
    · refine ⟨true, fun z => ?_⟩
      rw [hd]
      change Q • (orientedPoint true (orientedPoint true z)) = Q • z
      rw [orientedPoint_involutive]
  have hOrient {z : ℍ} (hz : (horizontalCoordinates z).2 ∈ Icc a b) :
      (horizontalCoordinates (orientedPoint reflect z)).2 ∈ Icc a b := by
    rwa [orientedPoint_height]
  have hQ (z : ℍ) (hz : (horizontalCoordinates z).2 ∈ Icc a b) :
      (e ⟨OrbitSurface.projection Γ (P • orientedPoint reflect z),hU (hs _ (hOrient hz))⟩).val =
        OrbitSurface.projection Δ (Q • z) := by
    rw [hE _ (hOrient hz),hReflect]
  let R : Set ℍ := horizontalCoordinates ⁻¹' (univ ×ˢ Icc a b)
  have hpre : IsPreconnected R := by
    rw [show R = horizontalCoordinates.symm '' (univ ×ˢ Icc a b) from
      (congrFun (Homeomorph.image_symm horizontalCoordinates) _).symm]
    exact ((isPreconnected_univ : IsPreconnected (univ : Set ℝ)).prod isPreconnected_Icc).image _
      horizontalCoordinates.symm.continuous.continuousOn
  let : PreconnectedSpace R := isPreconnected_iff_preconnectedSpace.mp hpre
  have hshift (r : ℝ) {z : ℍ} (hz : (horizontalCoordinates z).2 ∈ Icc a b) :
      (horizontalCoordinates (r +ᵥ z)).2 ∈ Icc a b := by
    rwa [horizontalCoordinates_vadd]
  have hNormal_period (z : ℍ) (j : ℤ) :
      OrbitSurface.projection Γ (P • z) = OrbitSurface.projection Γ (P • ((j:ℝ) +ᵥ z)) := by
    have hm := framed_parabolic_zpow P γ 1 hP j z
    rw [mul_one] at hm
    exact ((OrbitSurface.projection_smul Γ (γ ^ j) (P • z)).symm).trans
      (congrArg (OrbitSurface.projection Γ) (by
        change ((↑(γ ^ j : Γ) : SL(2,ℝ)) • (P • z)) = _
        rwa [Subgroup.coe_zpow]))
  have hπ (z : ℍ) (hz : (horizontalCoordinates z).2 ∈ Icc a b) :
      OrbitSurface.projection Δ (Q • z) = OrbitSurface.projection Δ (Q • ((1:ℝ) +ᵥ z)) := by
    rw [←hQ z hz, ←hQ ((1:ℝ) +ᵥ z) (hshift 1 hz)]
    apply congrArg (fun w : U => (e w).val)
    apply Subtype.ext
    change OrbitSurface.projection Γ (P • orientedPoint reflect z) =
      OrbitSurface.projection Γ (P • orientedPoint reflect ((1:ℝ) +ᵥ z))
    rw [orientedPoint_vadd]
    cases reflect
    · simpa [orientedPoint] using hNormal_period z 1
    · simpa [orientedPoint] using hNormal_period (orientedPoint true z) (-1)
  let z₀ := horizontalCoordinates.symm (0,a)
  have hz₀ : (horizontalCoordinates z₀).2 ∈ Icc a b := by
    simpa [z₀] using (show a ∈ Icc a b from ⟨le_rfl,hab.le⟩)
  let r₀ : R := ⟨z₀,mem_univ _,hz₀⟩
  obtain ⟨δ,hδ₀⟩ := (OrbitSurface.projection_eq_iff Δ _ _).mp (hπ z₀ hz₀)
  let f₁ (z : R) : ℍ := δ • (Q • z.val)
  let f₂ (z : R) : ℍ := Q • ((1:ℝ) +ᵥ z.val)
  have hf₁ : Continuous f₁ := (continuous_const_smul δ).comp
    ((continuous_const_smul Q).comp continuous_subtype_val)
  have hf₂ : Continuous f₂ := by
    simp only [f₂,←unipotent_smul]
    exact (continuous_const_smul Q).comp ((continuous_const_smul (unipotent 1)).comp continuous_subtype_val)
  have heq : OrbitSurface.projection Δ ∘ f₁ = OrbitSurface.projection Δ ∘ f₂ := by
    funext z
    rw [Function.comp_apply,Function.comp_apply,show f₁ z = δ • (Q • z.val) from rfl,
      OrbitSurface.projection_smul]
    exact hπ z.val z.property.2
  have hf := (OrbitSurface.projection_isCoveringMap Δ).eq_of_comp_eq hf₁ hf₂ heq r₀ hδ₀
  have hδ_act (z : ℍ) (hz : (horizontalCoordinates z).2 ∈ Icc a b) :
      (δ : SL(2,ℝ)) • (Q • z) = Q • ((1:ℝ) +ᵥ z) := congrFun hf ⟨z,mem_univ _,hz⟩
  have hδ_frame : inFrame Q δ = unipotent 1 ∨ inFrame Q δ = -unipotent 1 := by
    apply signed_unit_of_height_strip_action _ a b hab
    intro z hz
    rw [inFrame,mul_smul,mul_smul,hδ_act z hz,inv_smul_smul]
  have hδne : δ ≠ 1 := by
    intro hd
    have h := hδ_act z₀ hz₀
    rw [hd,Subgroup.coe_one,one_smul] at h
    have hreal := congrArg UpperHalfPlane.re ((isometry_smul ℍ Q).injective h)
    simp only [UpperHalfPlane.vadd_re] at hreal
    linarith
  have hδtrace : |Matrix.trace (δ : SL(2,ℝ)).val| = 2 := by
    rw [←trace_inFrame Q δ]
    exact signed_unipotent_abs_trace _ _ hδ_frame
  let Δ' := conjugatedGroup Δ Q
  let : DiscreteTopology Δ' := conjugatedGroup_discrete Δ Q
  let : IsCancelSMul Δ' ℍ := conjugatedGroup_free Δ Q
  let f := toFrameEquiv Δ Q
  have hfne : f δ ≠ 1 := fun hn => hδne (f.injective (hn.trans f.map_one.symm))
  obtain ⟨ρ,q,m,_,hm,_,hρact,hρprim,hδroot,hq_period,_⟩ :=
    exists_signed_parabolic_root Δ' (f δ) 1 hfne hδ_frame
  have hm_eq : m = 1 := by
    by_contra hn
    have hmR : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    have hmPos : (0:ℝ) < m := zero_lt_one.trans hmR
    have hq_eq : q = 1/(m:ℝ) := (eq_div_iff hmPos.ne').mpr (by linarith)
    have hq0 : 0 < q := by rw [hq_eq]; positivity
    have hq1 : q < 1 := by rw [hq_eq]; exact (div_lt_iff₀ hmPos).mpr (by simpa using hmR)
    have hρz : OrbitSurface.projection Δ (Q • z₀) = OrbitSurface.projection Δ (Q • (q +ᵥ z₀)) := by
      apply (OrbitSurface.projection_eq_iff Δ _ _).mpr
      refine ⟨f.symm ρ,?_⟩
      change ((f.symm ρ : Δ) : SL(2,ℝ)) • (Q • z₀) = Q • (q +ᵥ z₀)
      rw [original_action_in_frame,hρact]
    let zs := orientedPoint reflect z₀
    have hsource : OrbitSurface.projection Γ (P • zs) =
        OrbitSurface.projection Γ (P • orientedPoint reflect (q +ᵥ z₀)) := by
      rw [←hQ z₀ hz₀,←hQ (q +ᵥ z₀) (hshift q hz₀)] at hρz
      exact congrArg Subtype.val (e.injective (Subtype.ext hρz))
    obtain ⟨u,hu⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hsource
    have hdeep {z : ℍ} (hz : (horizontalCoordinates z).2 ∈ Icc a b) :
        P • z ∈ displacementRegion (γ : SL(2,ℝ)) (1/4) := by
      apply (displacementRegion_coordinate_height P γ 1 hP (by norm_num) (1/4) (by norm_num) _).mpr
      simpa only [cuspCutHeight,cuspCoordinates,Homeomorph.trans_apply,Homeomorph.smul_apply,inv_smul_smul]
        using ha.trans_le hz.1
    have huDeep : (u : SL(2,ℝ)) • (P • zs) ∈ displacementRegion (γ : SL(2,ℝ)) (1/4) := by
      change u • (P • zs) ∈ _
      rw [hu]
      exact hdeep (hOrient (hshift q hz₀))
    obtain ⟨j,hj⟩ := parabolic_identification_is_power Γ γ hγ.1 hγ.2.1 hγ.2.2
      (1/4) le_rfl u (P • zs) (hdeep (hOrient hz₀)) huDeep
    have hjq : (j : ℝ) = if reflect then -q else q := by
      change (u : SL(2,ℝ)) • (P • zs) = P • orientedPoint reflect (q +ᵥ z₀) at hu
      rw [hj,Subgroup.coe_zpow,framed_parabolic_zpow P γ 1 hP,mul_one,orientedPoint_vadd] at hu
      have hzEq := congrArg UpperHalfPlane.re ((isometry_smul ℍ P).injective hu)
      simp only [UpperHalfPlane.vadd_re] at hzEq
      change (j:ℝ) + zs.re = (if reflect then -q else q) + zs.re at hzEq
      linarith
    cases reflect
    · have hj0 : 0 < j := by exact_mod_cast (show 0 < (j:ℝ) by linarith [show (j:ℝ) = q from hjq])
      have hj1 : j < 1 := by exact_mod_cast (show (j:ℝ) < 1 by linarith [show (j:ℝ) = q from hjq])
      omega
    · have hj0 : j < 0 := by exact_mod_cast (show (j:ℝ) < 0 by linarith [show (j:ℝ) = -q from hjq])
      have hj1 : -1 < j := by exact_mod_cast (show (-1:ℝ) < (j:ℝ) by linarith [show (j:ℝ) = -q from hjq])
      omega
  have hδ_prim : δ ∈ primitiveParabolics Δ := by
    refine ⟨hδne,hδtrace,?_⟩
    intro v m' hm' hv
    apply hρprim (f v) m' hm'
    calc
      f v ^ m' = f (v ^ m') := (map_pow f v m').symm
      _ = f δ := congrArg f hv
      _ = ρ := by simpa only [hm_eq,pow_one] using hδroot
  refine ⟨δ,hδ_prim,Q,hδ_frame,?_⟩
  apply Subset.antisymm
  · rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rw [actualCuspBand_eq_projected_period Γ γ P hP] at hu
    obtain ⟨_,⟨⟨x,s⟩,hxs,rfl⟩,hxu⟩ := hu
    let w := horizontalCoordinates.symm (x,s)
    let z := orientedPoint reflect w
    have hw : (horizontalCoordinates w).2 ∈ Icc a b := by simpa [w] using hxs.2
    have hz : (horizontalCoordinates z).2 ∈ Icc a b := hOrient hw
    have hu_eq : (⟨OrbitSurface.projection Γ (P • orientedPoint reflect z),hU (hs _ (hOrient hz))⟩ : U) = u := by
      apply Subtype.ext
      change OrbitSurface.projection Γ (P • orientedPoint reflect (orientedPoint reflect w)) = u.val
      exact (congrArg (fun t => OrbitSurface.projection Γ (P • t)) (orientedPoint_involutive reflect w)).trans hxu
    rw [←hu_eq,hQ z hz]
    exact mem_actual_period_band_of_height Δ δ Q hδ_frame a b z hz
  · intro p hp
    rw [actualCuspBand_eq_projected_period Δ δ Q hδ_frame] at hp
    obtain ⟨_,⟨⟨x,s⟩,hxs,rfl⟩,rfl⟩ := hp
    let z := horizontalCoordinates.symm (x,s)
    have hz : (horizontalCoordinates z).2 ∈ Icc a b := by simpa [z] using hxs.2
    let u : U := ⟨OrbitSurface.projection Γ (P • orientedPoint reflect z),hU (hs _ (hOrient hz))⟩
    exact ⟨e u,⟨u,hs _ (hOrient hz),rfl⟩,hQ z hz⟩

end WP.V5.Stage1.IsometricTransplant
