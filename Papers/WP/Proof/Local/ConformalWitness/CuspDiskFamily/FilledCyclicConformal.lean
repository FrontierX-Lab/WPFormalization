import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.FilledCyclicQuotient
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.FilledGreenLimit
import Papers.WP.Proof.Local.V5Uniformization
import Math.Geometry.HyperbolicCayley

/-! Explicit holomorphic coordinates for the original trivial and parabolic
cyclic fillings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open Set Filter Topology IsManifold
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff

namespace WP.V5.Local.ConformalWitness.CuspDiskFamily

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk WP.V5.Local.ConformalWitness.FilledComplex

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem parabolic_power_injective
    (A P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hForm : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q) :
    Function.Injective (fun n : ℤ => A ^ n) := by
  intro n m h
  change A ^ n = A ^ m at h
  have hShift : P • (((n : ℝ) * q) +ᵥ UpperHalfPlane.I) =
      P • (((m : ℝ) * q) +ᵥ UpperHalfPlane.I) := by
    rw [← framed_parabolic_zpow P A q hForm n, ← framed_parabolic_zpow P A q hForm m, h]
  have hXY := (isometry_smul ℍ P).injective hShift
  have hRe := congrArg UpperHalfPlane.re hXY
  rw [UpperHalfPlane.vadd_re, UpperHalfPlane.vadd_re] at hRe
  exact_mod_cast (mul_right_cancel₀ hq (add_right_cancel hRe))

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem cyclic_primitive_parabolic_sign
    (g : Γ) (hGen : ∀ a : Γ, ∃ n : ℤ, a = g ^ n)
    (a : primitiveParabolics Γ) : a.val = g ∨ a.val = g⁻¹ := by
  obtain ⟨n,hn⟩ := hGen a.val
  by_cases hp : 2 ≤ n
  · have hNat : 2 ≤ n.toNat := by omega
    have hZ : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
    have hP : g ^ n.toNat = a.val := by rw [← zpow_natCast,hZ,← hn]
    exact (a.property.2.2 g n.toNat hNat hP).elim
  by_cases hm : n ≤ -2
  · have hNat : 2 ≤ (-n).toNat := by omega
    have hZ : (((-n).toNat : ℕ) : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    have hM : (g⁻¹) ^ (-n).toNat = a.val := by
      rw [← zpow_natCast,hZ,inv_zpow,← zpow_neg,neg_neg,← hn]
    exact (a.property.2.2 g⁻¹ (-n).toNat hNat hM).elim
  have hCases : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  rcases hCases with h | h | h
  · exact Or.inr (by simpa only [h,zpow_neg_one] using hn)
  · exact (a.property.1 (by simpa only [h,zpow_zero] using hn)).elim
  · exact Or.inl (by simpa only [h,zpow_one] using hn)

private theorem cyclic_parabolic_cusp_coordinate
    (g : Γ) (hg : g ≠ 1) (hTr : |Matrix.trace (g : SL(2, ℝ)).val| = 2)
    (hGen : ∀ a : Γ, ∃ n : ℤ, a = g ^ n) :
    ∃ c : ParabolicCuspClass Γ, (∀ e : ParabolicCuspClass Γ, e = c) ∧
      Γ = Subgroup.zpowers ((cuspClassPrimitive Γ c).val : SL(2, ℝ)) := by
  obtain ⟨P,q,hForm⟩ := exists_signed_unipotent_frame g hTr
  let Γ' := WP.Geometry.HyperbolicCollar.conjugatedGroup Γ P
  let : IsCancelSMul Γ' ℍ := WP.Geometry.HyperbolicCollar.conjugatedGroup_free Γ P
  let E : Γ ≃* Γ' := toFrameEquiv Γ P
  have hne : E g ≠ 1 := by
    intro h
    exact hg (E.injective (by simpa using h))
  have hq : q ≠ 0 := signed_parameter_ne_zero Γ' (E g) q hne hForm
  have hInj := parabolic_power_injective (g : SL(2, ℝ)) P q hq hForm
  have hPrim : g ∈ primitiveParabolics Γ := by
    refine ⟨hg,hTr,?_⟩
    intro a k hk he
    obtain ⟨n,rfl⟩ := hGen a
    have hEq : (g : SL(2, ℝ)) ^ (n * (k : ℤ)) = (g : SL(2, ℝ)) ^ (1 : ℤ) := by
      rw [zpow_mul,zpow_natCast,zpow_one]
      exact_mod_cast congrArg Subtype.val he
    have hNK := hInj hEq
    have hDiv : (k : ℤ) ∣ 1 := ⟨n, by simpa only [mul_comm] using hNK.symm⟩
    have hDivN : k ∣ 1 := by exact_mod_cast hDiv
    exact (by omega : k ≠ 1) (Nat.eq_one_of_dvd_one hDivN)
  let c : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) ⟨g,hPrim⟩
  have hAll (e : ParabolicCuspClass Γ) : e = c := by
    induction e using Quotient.inductionOn with
    | _ a =>
      apply (parabolicCuspClass_eq_iff Γ a ⟨g,hPrim⟩).mpr
      rcases cyclic_primitive_parabolic_sign Γ g hGen a with hg₁ | hg₂
      · exact ⟨1,Or.inl (by simp [hg₁])⟩
      · exact ⟨1,Or.inr (by simp [hg₂])⟩
  have hG : Γ = Subgroup.zpowers (g : SL(2, ℝ)) := by
    apply le_antisymm
    · intro A hA
      obtain ⟨n,hn⟩ := hGen ⟨A,hA⟩
      refine Subgroup.mem_zpowers_iff.mpr ⟨n,?_⟩
      exact (congrArg Subtype.val hn).symm
    · exact Subgroup.zpowers_le.mpr g.property
  refine ⟨c,hAll,?_⟩
  rcases cyclic_primitive_parabolic_sign Γ g hGen (cuspClassPrimitive Γ c) with he | he
  · rw [he]; exact hG
  · rw [he,Subgroup.coe_inv,Subgroup.zpowers_inv]; exact hG


private theorem analytic_descended_coordinate (f : OrbitSurface Γ → ℂ) (F : ℍ → ℂ)
    (hProj : ∀ z, f (OrbitSurface.projection Γ z) = F z)
    (hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := by
  intro p
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ p
  let e := OrbitSurface.localInverse Γ z
  have hp : OrbitSurface.projection Γ z ∈ e.source :=
    (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.apply_self_mem_localInverseAt_source
  apply ((hF _).comp _ (OrbitSurface.analyticAt_localInverse Γ z hp)).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with x hx
  have he : OrbitSurface.projection Γ (e x) = x := by
    simpa only [e, OrbitSurface.localInverse_symm] using e.left_inv hx
  change f x = F (e x)
  rw [← hProj, he]

private theorem filled_coordinate_center_germ (f : OrbitSurface Γ → ℂ)
    (c : ParabolicCuspClass Γ)
    (hc : ∀ w : PuncturedDisk fillRadius, f (classDiskMap Γ fillCut fillCut_pos c w) = w.val) :
    ∀ᶠ w in 𝓝 (0 : ℂ), Sum.elim f (fun _ => (0 : ℂ)) ((centerFilledChart Γ c).symm w) = w := by
  have hZero : ‖(0 : ℂ)‖ < fillRadius := by
    simpa only [norm_zero] using cuspDiskRadius_pos fillCut
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hZero] with w hw
  rw [centerFilledChart_symm_apply Γ c w hw]
  by_cases h : w = 0
  · simp [centerChart, h, newPoint]
  · simpa only [centerChart, dite_eq_right h, oldPoint, Sum.elim_inl] using hc ⟨w,h,hw⟩

private theorem analytic_filled_coordinate (f : OrbitSurface Γ → ℂ)
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f)
    (hc : ∀ (c : ParabolicCuspClass Γ) (w : PuncturedDisk fillRadius),
      f (classDiskMap Γ fillCut fillCut_pos c w) = w.val) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun p : FilledPoint Γ => Sum.elim f (fun _ => (0 : ℂ)) p) := by
  let F : FilledPoint Γ → ℂ := Sum.elim f (fun _ => 0)
  have hr : Set.range (𝓘(ℂ)) = Set.univ := by simp
  intro p
  apply contMDiffAt_iff_source.mpr
  rw [hr, contMDiffWithinAt_univ]
  cases p with
  | inl p =>
    change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (F ∘ (oldFilledChart Γ p).symm) (oldFilledChart Γ p (oldPoint Γ p))
    rw [oldFilledChart_oldPoint]
    have he : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ p).symm (chartAt ℂ p p) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas p) (mem_chart_target ℂ p)
    exact (hf _).comp _ he
  | inr c =>
    change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (F ∘ (centerFilledChart Γ c).symm) (centerFilledChart Γ c (newPoint Γ c))
    have hZero : ‖(0 : ℂ)‖ < fillRadius := by
      simpa only [norm_zero] using cuspDiskRadius_pos fillCut
    have hz : centerChart Γ c ⟨0, hZero⟩ = newPoint Γ c := by simp [centerChart]
    rw [← hz, centerFilledChart_on_disk]
    apply (contMDiffAt_id (I := 𝓘(ℂ)) (n := ω) (x := (0 : ℂ))).congr_of_eventuallyEq
    exact filled_coordinate_center_germ Γ f c (hc c)

private theorem unitDisc_of_filled_coordinate (f : FilledPoint Γ → ℂ)
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f) (hBound : ∀ x, ‖f x‖ < 1)
    (hInj : Function.Injective f)
    (hGerms : ∀ w : ℂ, ‖w‖ < 1 →
      ∃ g : ℂ → FilledPoint Γ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω g w ∧
        ∀ᶠ v in 𝓝 w, f (g v) = v) :
    Nonempty (FilledPoint Γ ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ WP.V5.Local.unitDisc) := by
  let F : FilledPoint Γ → WP.V5.Local.unitDisc := fun p =>
    ⟨f p, by
      change f p ∈ Metric.ball (0 : ℂ) 1
      simpa only [Metric.mem_ball, dist_zero_right] using hBound p⟩
  have hBij : Function.Bijective F := by
    refine ⟨fun _ _ h => hInj (congrArg Subtype.val h), fun w => ?_⟩
    have hw : ‖w.val‖ < 1 := by
      have h : w.val ∈ Metric.ball (0 : ℂ) 1 := w.property
      simpa only [Metric.mem_ball, dist_zero_right] using h
    obtain ⟨g,_,hg⟩ := hGerms w hw
    exact ⟨g w, Subtype.ext hg.self_of_nhds⟩
  let e := Equiv.ofBijective F hBij
  refine ⟨{ toEquiv := e, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }⟩
  · exact (ContMDiff.subtypeVal_comp_iff WP.V5.Local.unitDisc F).mp (hf.of_le (by simp))
  · intro w
    have hw : ‖w.val‖ < 1 := by
      have h : w.val ∈ Metric.ball (0 : ℂ) 1 := w.property
      simpa only [Metric.mem_ball, dist_zero_right] using h
    obtain ⟨g,hg,hRight⟩ := hGerms w hw
    have hAnalytic : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun v : WP.V5.Local.unitDisc => g v.val) w :=
      contMDiffAt_subtype_iff.mpr hg
    apply (hAnalytic.of_le (by simp)).congr_of_eventuallyEq
    filter_upwards [continuous_subtype_val.continuousAt.eventually hRight] with v hv
    apply hInj
    rw [hv]
    exact congrArg Subtype.val (e.apply_symm_apply v)

private theorem actual_parabolic_filled_biholomorphic_disc
    (c : ParabolicCuspClass Γ) (hAll : ∀ e : ParabolicCuspClass Γ, e = c)
    (hΓ : Γ = Subgroup.zpowers ((cuspClassPrimitive Γ c).val : SL(2, ℝ))) :
    Nonempty (FilledPoint Γ ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ WP.V5.Local.unitDisc) := by
  let a := (cuspClassPrimitive Γ c).val
  let P := cuspClassFrame Γ c
  let q := cuspClassShift Γ c
  let hform := cuspClassFrame_form Γ c
  let hq := cuspClassShift_ne_zero Γ c
  let f : OrbitSurface Γ → ℂ := Quotient.lift (upstairsCuspQ P q) fun z w h =>
    (upstairsCuspQ_eq_iff_projection P a q hform hq z w).mpr
      (by rw [← hΓ]; exact Quotient.sound h)
  have hProj (z : ℍ) : f (OrbitSurface.projection Γ z) = upstairsCuspQ P q z := rfl
  have hf := analytic_descended_coordinate Γ f _ hProj (analytic_upstairsCuspQ P q)
  have hCenter (w : PuncturedDisk fillRadius) : f (classDiskMap Γ fillCut fillCut_pos c w) = w.val := by
    let e := cyclicCuspDiskHomeomorph P a q hform hq fillCut fillCut_pos
    let u := e.symm w
    obtain ⟨z, hz⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers (a : SL(2, ℝ))) u.val
    have hzD : z ∈ displacementRegion a fillCut :=
      (projection_mem_cyclicCusp a fillCut z).mp (hz ▸ u.property)
    have hzU : (⟨OrbitSurface.projection (Subgroup.zpowers (a : SL(2, ℝ))) z,
        (projection_mem_cyclicCusp a fillCut z).mpr hzD⟩ : cyclicCusp a fillCut) = u :=
      Subtype.ext hz
    have hzW := congrArg e hzU
    rw [show e u = w from e.apply_symm_apply w] at hzW
    have hRead : classDiskMap Γ fillCut fillCut_pos c w = OrbitSurface.projection Γ z := by
      rw [← hzW]
      exact cuspDiskInclusion_projection Γ a P q hform hq fillCut fillCut_pos z hzD
    rw [hRead, hProj]
    exact (cyclicCuspDiskHomeomorph_projection P a q hform hq fillCut fillCut_pos z hzD).symm.trans
      (congrArg Subtype.val hzW)

  let F : FilledPoint Γ → ℂ := Sum.elim f (fun _ => 0)
  have hAnalytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F :=
    analytic_filled_coordinate Γ f hf (fun d => by rw [hAll d]; exact hCenter)
  have hOldNe (p : OrbitSurface Γ) : f p ≠ 0 := by
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
    exact (upstairsCuspQ_mem_disk P q hq z).1
  have hOldInj : Function.Injective f := by
    intro x y h
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ x
    obtain ⟨w,rfl⟩ := OrbitSurface.projection_surjective Γ y
    rw [hProj,hProj] at h
    rw [hΓ]
    exact (upstairsCuspQ_eq_iff_projection P a q hform hq z w).mp h
  apply unitDisc_of_filled_coordinate Γ F hAnalytic
  · intro x
    cases x with
    | inl p =>
      obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
      exact (upstairsCuspQ_mem_disk P q hq z).2
    | inr d => simp [F]
  · intro x y h
    cases x with
    | inl p =>
      cases y with
      | inl r => exact congrArg (oldPoint Γ) (hOldInj h)
      | inr d => exact (hOldNe p h).elim
    | inr d =>
      cases y with
      | inl r => exact (hOldNe r h.symm).elim
      | inr b => exact congrArg (newPoint Γ) ((hAll d).trans (hAll b).symm)
  · intro w hw
    by_cases hZero : w = 0
    · subst w
      have ht : (0 : ℂ) ∈ (centerFilledChart Γ c).target := by
        rw [centerFilledChart_target]
        simpa only [mem_ofPred_eq, norm_zero] using cuspDiskRadius_pos fillCut
      have ha : centerFilledChart Γ c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (FilledPoint Γ) :=
        IsManifold.subset_maximalAtlas (Or.inr ⟨c,rfl⟩)
      exact ⟨(centerFilledChart Γ c).symm, contMDiffAt_symm_of_mem_maximalAtlas ha ht,
        filled_coordinate_center_germ Γ f c hCenter⟩
    · let z := Function.Periodic.invQParam |q| w
      have hz : 0 < z.im := Function.Periodic.im_invQParam_pos_of_norm_lt_one
        (abs_pos.mpr hq) hw hZero
      have hzw : Function.Periodic.qParam |q| z = w :=
        Function.Periodic.qParam_right_inv (abs_ne_zero.mpr hq) hZero
      obtain ⟨L,hLa,hLz,hLr⟩ := exists_analytic_q_inverse |q| (abs_ne_zero.mpr hq) z
      rw [hzw] at hLa hLz hLr
      have hLy : 0 < (L w).im := by rwa [hLz]
      let g : ℂ → FilledPoint Γ := fun v =>
        oldPoint Γ (OrbitSurface.projection Γ (P • UpperHalfPlane.ofComplex (L v)))
      have hP : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun u : ℍ => P • u) :=
        UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ P) (by simp)
      have hH := (UpperHalfPlane.contMDiffAt_ofComplex (n := ω) hLy).comp w hLa.contDiffAt.contMDiffAt
      have hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω g w :=
        (oldPoint_analytic Γ _).comp w ((OrbitSurface.analytic_projection Γ _).comp w
          ((hP _).comp w hH))
      refine ⟨g,hg,?_⟩
      filter_upwards [hLr,
        hLa.continuousAt.eventually ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hLy)]
        with v hvQ hvIm
      change f (OrbitSurface.projection Γ (P • UpperHalfPlane.ofComplex (L v))) = v
      rw [hProj]
      change Function.Periodic.qParam |q| (P⁻¹ • (P • UpperHalfPlane.ofComplex (L v)) : ℍ) = v
      rw [inv_smul_smul, UpperHalfPlane.ofComplex_apply_of_im_pos hvIm]
      exact hvQ


private theorem actual_trivial_filled_biholomorphic_disc (hΓ : Γ = ⊥) :
    Nonempty (FilledPoint Γ ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ WP.V5.Local.unitDisc) := by
  let e := WP.Geometry.HyperbolicBoundary.cayleyHomeomorph
  open WP.Geometry.HyperbolicBoundary in
  have hCayley : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω cayley := by
    intro z
    have hC : ContDiffAt ℂ ω (fun w : ℂ => (w - Complex.I) / (w + Complex.I)) z :=
      (contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.add contDiffAt_const)
        (cayley_denominator_ne_zero z)
    exact hC.contMDiffAt.comp z (UpperHalfPlane.contMDiff_coe z)
  have hsub (a : Γ) : a = 1 := by
    apply Subtype.ext
    exact Subgroup.mem_bot.mp (hΓ ▸ a.property)
  have hEmpty (c : ParabolicCuspClass Γ) : False :=
    (cuspClassPrimitive Γ c).property.1 (hsub _)
  open WP.Geometry.HyperbolicBoundary in
  let f : OrbitSurface Γ → ℂ := Quotient.lift cayley fun z w h => by
    obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp (Quotient.sound h)
    rw [hsub a, one_smul] at ha
    rw [ha]
  open WP.Geometry.HyperbolicBoundary in
  have hProj (z : ℍ) : f (OrbitSurface.projection Γ z) = cayley z := rfl
  have hf := analytic_descended_coordinate Γ f _ hProj hCayley
  let F : FilledPoint Γ → ℂ := Sum.elim f (fun _ => 0)
  have hAnalytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω F :=
    analytic_filled_coordinate Γ f hf (fun c _ => (hEmpty c).elim)
  apply unitDisc_of_filled_coordinate Γ F hAnalytic
  · intro x
    cases x with
    | inl p =>
      obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
      exact WP.Geometry.HyperbolicBoundary.cayley_norm_lt_one z
    | inr c => exact (hEmpty c).elim
  · intro x y h
    cases x with
    | inl p =>
      cases y with
      | inl r =>
        obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
        obtain ⟨w,rfl⟩ := OrbitSurface.projection_surjective Γ r
        change (e z).val = (e w).val at h
        rw [e.injective (Subtype.ext h)]
      | inr c => exact (hEmpty c).elim
    | inr c => exact (hEmpty c).elim
  · open WP.Geometry.HyperbolicBoundary in
    intro w hw
    have hPos := inverseCayley_im_pos w hw
    have hInv : ContDiffAt ℂ ω inverseCayley w :=
      (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).div
        (contDiffAt_const.sub contDiffAt_id) (one_sub_ne_zero_of_norm_lt_one w hw)
    let g : ℂ → FilledPoint Γ := fun v =>
      oldPoint Γ (OrbitSurface.projection Γ (UpperHalfPlane.ofComplex (inverseCayley v)))
    have hLift := (UpperHalfPlane.contMDiffAt_ofComplex (n := ω) hPos).comp w hInv.contMDiffAt
    have hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω g w :=
      (oldPoint_analytic Γ _).comp w ((OrbitSurface.analytic_projection Γ _).comp w hLift)
    refine ⟨g,hg,?_⟩
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with v hv
    let V : Metric.ball (0 : ℂ) 1 :=
      ⟨v, by simpa only [Metric.mem_ball, dist_zero_right] using hv⟩
    have he : e.symm V = UpperHalfPlane.ofComplex (inverseCayley v) := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos (inverseCayley_im_pos v hv)]
      rfl
    change f (OrbitSurface.projection Γ (UpperHalfPlane.ofComplex (inverseCayley v))) = v
    rw [hProj,← he]
    exact congrArg Subtype.val (e.apply_symm_apply V)

/-- The actual cusp filling is analytically the disk in the elementary
branch of §20.2. X.1 excludes the hyperbolic cylinder. The remaining cases
use the original Cayley and parabolic cusp charts. -/
theorem actual_cyclic_filled_biholomorphic_disc
    (hCyclic : IsCyclic Γ) (hSides : HasFiniteWaistSide Γ) :
    Nonempty (FilledPoint Γ ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ WP.V5.Local.unitDisc) := by
  obtain ⟨A, hGen⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top Γ).mp hCyclic
  by_cases hA : A = 1
  · exact actual_trivial_filled_biholomorphic_disc Γ (hGen.symm.trans (by simp [hA]))
  have hAΓ : A ∈ Γ := hGen ▸ Subgroup.mem_zpowers A
  let a : Γ := ⟨A, hAΓ⟩
  have hTrace : |Matrix.trace A.val| = 2 :=
    (lt_or_eq_of_le (abs_trace_ge_two_of_mem Γ A hAΓ)).resolve_left
      (cyclic_finiteWaistSide_generator_not_hyperbolic Γ A hGen.symm hSides) |>.symm
  have hPow (b : Γ) : ∃ n : ℤ, b = a ^ n := by
    have hb : b.val ∈ Subgroup.zpowers A := hGen.symm ▸ b.property
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hb
    exact ⟨n, Subtype.ext (by simpa only [Subgroup.coe_zpow] using hn.symm)⟩
  obtain ⟨c,hAll,hGroup⟩ := cyclic_parabolic_cusp_coordinate Γ a
    (fun h => hA (congrArg Subtype.val h)) hTrace hPow
  exact actual_parabolic_filled_biholomorphic_disc Γ c hAll hGroup

section Native

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1

local instance cyclicConformalDiscrete (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    DiscreteTopology l.group :=
  CoherentLift.lift_discrete (Deck G) l

local instance cyclicConformalFree (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck G) G.property.2
  exact CoherentLift.lift_free (Deck G) l

/-- The elementary conclusion on the native PSL quotient. The
biholomorphism uses the original lift charts and the same filled points. -/
theorem actual_native_cyclic_filled_biholomorphic_disc
    (G : SurfaceGroup) (l : SL2Lift (Deck G))
    (hCyclic : IsCyclic (Deck G)) (hSides : HasFiniteWaistSide l.group) :
    Nonempty (NativeFilledPoint G l ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ unitDisc) := by
  obtain ⟨e⟩ := actual_cyclic_filled_biholomorphic_disc l.group
    (l.equivalence.isCyclic.mpr hCyclic) hSides
  exact ⟨(AnchoredHull.actual_filledLift_biholomorphism G l).symm.trans e⟩

end Native

end WP.V5.Local.ConformalWitness.CuspDiskFamily
