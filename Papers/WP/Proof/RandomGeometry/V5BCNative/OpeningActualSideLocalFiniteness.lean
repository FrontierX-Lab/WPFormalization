import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningOriginLabelTransport
import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningActualCoreChamber
import Papers.WP.Proof.Geometry.CompactConvexNoParabolic
import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements

/-! Compact sets meet only finitely many translates of the actual
positive opening's paired sides. The proof uses their two physical
ideal ends and properness of the very same deck action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology Classical

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.CuspOpening SideDevelopment
open WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.Spectral.MixedPeripheralProof
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicCusps WP.V5.Spectral.ActualCuspCountProof

private theorem parabolic_psl_nonidentity {p : PSL2} (hp : IsParabolicPSL p) : p ≠ 1 := by
  obtain ⟨A,rfl,hA⟩ := hp
  intro he
  obtain ⟨a,_,ha⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp
    ((QuotientGroup.eq_one_iff A).mp he)
  exact hA.1 ⟨a,ha⟩

private theorem shift_upstairs_displacement (Γ : SurfaceGroup)
    (l : SL2Lift (Deck Γ)) (K : Set ℍ) (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (A : SL(2,ℝ)), (QuotientGroup.mk A:PSL2) ∈ Γ.val.group →
        (QuotientGroup.mk A:PSL2) ≠ 1 →
        ∀ (γ : l.group) (z : ℍ), γ • z ∈ K → ε ≤ dist z (A • z) := by
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  obtain ⟨ε,hε,hGap⟩ := compact_uniform_displacement_gap l.group K hK UpperHalfPlane.I
  refine ⟨ε,hε,?_⟩
  intro A hA hAne γ z hz
  let a : Deck Γ := ⟨QuotientGroup.mk A,hA⟩
  let β := l.equivalence.symm a
  have hp : (QuotientGroup.mk (β : SL(2,ℝ)):PSL2) = QuotientGroup.mk A := by
    rw [l.projects]
    change (l.equivalence (l.equivalence.symm a):PSL2) = _
    rw [MulEquiv.apply_symm_apply]
  have hβ : β ≠ 1 := by
    intro h
    rw [h,Subgroup.coe_one,QuotientGroup.mk_one] at hp
    exact hAne hp.symm
  let η := γ*β*γ⁻¹
  have hη : η ≠ 1 := by
    intro h
    have hEq := congrArg (fun x : l.group => γ⁻¹*x*γ) h
    exact hβ (by simpa [η,mul_assoc] using hEq)
  have hAct : A • z = β • z := by
    change A • z = (β:SL(2,ℝ)) • z
    rw [←mk_smul,←mk_smul,hp]
  have h := hGap (γ • z) hz η hη
  change ε ≤ dist (γ • z) (η • (γ • z)) at h
  simp only [η,mul_smul,inv_smul_smul,(OrbitSurface.isometry_action l.group γ).dist_eq] at h
  simpa only [hAct] using h

private theorem trace_two_upper_shift {A : SL(2,ℝ)} (h : A 1 0 = 0)
    (ht : Matrix.trace A.val = 2) : A = unipotent (A 0 1) := by
  have hSum : A 0 0+A 1 1 = 2 := by simpa [Matrix.trace_fin_two] using ht
  have hDet := A.property
  rw [Matrix.det_fin_two] at hDet
  change A 0 0*A 1 1-A 0 1*A 1 0 = 1 at hDet
  rw [h,mul_zero,sub_zero] at hDet
  have hA : A 0 0 = 1 := by
    nlinarith only [hDet,hSum,sq_nonneg (A 0 0-1),
      congrArg (fun x : ℝ => x * A 0 0) hSum]
  have hB : A 1 1 = 1 := by linarith only [hSum,hA]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [unipotent,h,hA,hB]

private theorem upper_signed_unipotent_of_parabolic {A : SL(2,ℝ)} (h : A 1 0 = 0)
    (hPar : IsParabolicPSL (QuotientGroup.mk A)) :
    ∃ q : ℝ, A = unipotent q ∨ A = -unipotent q := by
  have ht := matrix_parabolic_trace A ((isParabolicPSL_mk_iff _).mp hPar)
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 2)).mp ht with he|he
  · exact ⟨A 0 1,Or.inl (trace_two_upper_shift h he)⟩
  · have h' : (-A) 1 0 = 0 := by simp [h]
    have ht' : Matrix.trace (-A).val = 2 := by
      rw [Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,he]
      norm_num
    have hn := trace_two_upper_shift h' ht'
    exact ⟨(-A) 0 1,Or.inr (by rw [←hn,neg_neg])⟩

private theorem quarter_turn_height_on_axis {z : ℍ} (hz : z.re = 0) :
    (oldOpeningOriginFrame • z).im = 1/z.im := by
  have h : ((oldOpeningOriginFrame • z:ℍ):ℂ) = -(1:ℂ)/(z:ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    norm_num [oldOpeningOriginFrame]
  have hSq : Complex.normSq (z:ℂ) = z.im^2 := by
    rw [Complex.normSq_apply]
    change z.re*z.re+z.im*z.im = z.im^2
    rw [hz,zero_mul,zero_add,pow_two]
  change (((oldOpeningOriginFrame • z:ℍ):ℂ)).im = 1/z.im
  rw [h,Complex.div_im,hSq]
  simp only [Complex.neg_im,Complex.one_im,neg_zero,Complex.neg_re,Complex.one_re,
    zero_mul,neg_mul,one_mul,UpperHalfPlane.coe_im]
  field_simp [z.im_pos.ne']
  ring

private theorem parabolic_fix_zero_displacement {A : SL(2,ℝ)} (hA : A 0 1 = 0)
    (hPar : IsParabolicPSL (QuotientGroup.mk A)) :
    ∃ q : ℝ, ∀ z : ℍ, z.re = 0 → dist z (A • z) ≤ |q| * z.im := by
  let J := oldOpeningOriginFrame
  let B := J*A*J⁻¹
  have hB : B 1 0 = 0 := by
    have hInv : J⁻¹.val = (!![0,1;-1,0]:Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [idealFrame_inverse_val]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [J,oldOpeningOriginFrame]
    change ((!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℝ)*A.val*(J⁻¹).val) 1 0 = 0
    rw [hInv]
    simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,hA]
  have hp : IsParabolicPSL (QuotientGroup.mk B) := by
    rw [show B = J*A*J⁻¹ from rfl,QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv]
    exact parabolic_conjugate _ _ hPar
  obtain ⟨q,hq⟩ := upper_signed_unipotent_of_parabolic hB hp
  refine ⟨q,?_⟩
  intro z hz
  have hBz : B • (J • z) = unipotent q • (J • z) := by
    rcases hq with hq|hq
    · rw [hq]
    · rw [hq,WP.Geometry.HyperbolicModel.Axial.neg_smul]
  have he : J • (A • z) = B • (J • z) := by
    simp only [B,mul_smul,inv_smul_smul]
  rw [←(isometry_smul ℍ J).dist_eq,he,hBz]
  have h := unipotent_displacement_le q (J • z)
  change _ ≤ |q|/(oldOpeningOriginFrame • z).im at h
  rw [quarter_turn_height_on_axis hz] at h
  simpa only [one_div,div_inv_eq_mul] using h

private theorem framed_shift_displacement (B A : SL(2,ℝ)) (z : ℍ) :
    dist (B • z) ((B*A*B⁻¹) • (B • z)) = dist z (A • z) := by
  rw [mul_smul,mul_smul,inv_smul_smul,(isometry_smul ℍ B).dist_eq]

private theorem isCompact_bounded_vertical_side (B : SL(2,ℝ)) (x a b : ℝ) (ha : 0 < a) :
    IsCompact ((fun z : ℍ => B • z) '' {z : ℍ | z.re = x ∧ z.im ∈ Icc a b}) := by
  let E : Icc a b → ℍ := fun y => openingRailPoint x y (ha.trans_le y.property.1)
  have hE : Continuous E := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun y : Icc a b => (⟨x,y.val⟩:ℂ))
    exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_subtype_val)
  have hr : range E = {z : ℍ | z.re = x ∧ z.im ∈ Icc a b} := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨rfl,y.property⟩
    · rintro ⟨hx,hy⟩
      exact ⟨⟨z.im,hy⟩,UpperHalfPlane.ext_re_im hx.symm rfl⟩
  rw [←hr]
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (isCompact_range hE).image (continuous_const_smul B)

private theorem finite_translates_of_vertical_height_bounds (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] (B : SL(2,ℝ)) (x : ℝ) (K : Set ℍ) (hK : IsCompact K)
    (a b : ℝ) (ha : 0 < a)
    (hb : ∀ γ : Δ, ∀ z : ℍ, z.re = x → γ • (B • z) ∈ K → z.im ∈ Icc a b) :
    {γ : Δ | (((fun z : ℍ => γ • z) '' ((fun z : ℍ => B • z) ''
      {z : ℍ | z.re = x})) ∩ K).Nonempty}.Finite := by
  have h := finite_disjoint_inter_image (Γ:=Δ) (isCompact_bounded_vertical_side B x a b ha) hK
  apply h.subset
  rintro γ ⟨_,⟨⟨_,⟨z,hz,rfl⟩,rfl⟩,hγ⟩⟩
  exact ⟨γ • (B • z),⟨B • z,⟨z,⟨hz,hb γ z hz hγ⟩,rfl⟩,rfl⟩,hγ⟩

private theorem unipotent_one_nonidentity : (QuotientGroup.mk (unipotent 1):PSL2) ≠ 1 := by
  intro h
  have hAct : unipotent 1 • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [←mk_smul,h,one_smul]
  have hRe := congrArg UpperHalfPlane.re hAct
  rw [unipotent_smul,UpperHalfPlane.vadd_re] at hRe
  linarith only [hRe]

private theorem framed_parabolic_lower_end_bound (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (B : SL(2,ℝ)) (x : ℝ) (K : Set ℍ) (hK : IsCompact K)
    (C : SL(2,ℝ)) (hC : C 0 1 = 0) (hPar : IsParabolicPSL (QuotientGroup.mk C))
    (hDeck : (QuotientGroup.mk ((B*unipotent x)*C*(B*unipotent x)⁻¹):PSL2) ∈ Γ.val.group) :
    ∃ a : ℝ, 0 < a ∧ ∀ γ : l.group, ∀ z : ℍ, z.re = x → γ • (B • z) ∈ K → a ≤ z.im := by
  obtain ⟨ε,hε,hGap⟩ := shift_upstairs_displacement Γ l K hK
  obtain ⟨q,hq⟩ := parabolic_fix_zero_displacement hC hPar
  let J := B*unipotent x
  let A := J*C*J⁻¹
  have hA : (QuotientGroup.mk A:PSL2) ≠ 1 := by
    apply parabolic_psl_nonidentity
    rw [show A = J*C*J⁻¹ from rfl,QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv]
    exact parabolic_conjugate _ _ hPar
  have hPos : 0 < |q|+1 := by positivity
  refine ⟨ε/(|q|+1),div_pos hε hPos,?_⟩
  intro γ z hz hγ
  let u := openingRailPoint 0 z.im z.im_pos
  have hzU : unipotent x • u = z := by
    apply UpperHalfPlane.ext_re_im
    · rw [unipotent_smul,UpperHalfPlane.vadd_re]
      change x+0 = z.re
      rw [add_zero,hz]
    · rw [unipotent_smul,UpperHalfPlane.vadd_im]
      rfl
  have hBu : B • z = J • u := by
    rw [←hzU]
    exact (mul_smul _ _ _).symm
  have hD := hGap A hDeck hA γ (B • z) hγ
  rw [hBu,framed_shift_displacement J C u] at hD
  apply (div_le_iff₀ hPos).mpr
  have hE := hq u rfl
  change dist u (C • u) ≤ |q| * z.im at hE
  nlinarith only [hD,hE,z.im_pos]

/-- The actual old vertical sides in the positive fold group have
locally finite translates, because both ends are actual parabolic
ends of that same group. -/
theorem actual_opening_non_target_vertical_sides_locallyFinite
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (d : ℝ) (hd : 0 ≤ d)
    (p : List Bool) (hp : ValidAddress (.inl t.val) p)
    (hLeaf : IsLeaf (.inl t.val) (addressVertex (.inl t.val) p hp)) (j : Fin 2) :
    let D := R.geometry.atlas
    let l := openingFoldCoherentLift D d hd
    let v := addressVertex (.inl t.val) p hp
    LocallyFinite (fun γ : l.group => (fun z : ℍ => γ • z) ''
      ((fun z : ℍ => D.chart v • z) '' {z : ℍ | z.re = (j.val:ℝ)})) := by
  let D := R.geometry.atlas
  let Γ := openingFoldSurfaceGroup D d hd
  let l := openingFoldCoherentLift D d hd
  let v := addressVertex (.inl t.val) p hp
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  obtain ⟨B,hB,hHigh,hLow⟩ := actual_opening_non_target_vertical_side_parabolic_ends t R d hd p hp hLeaf
  let x : ℝ := j.val
  obtain ⟨C,hC,hPar,hDeck⟩ := hLow j
  have hF : (fun z : ℍ => D.chart v • z) = fun z => B • z := by
    funext z
    rw [←hB,mk_smul]
  dsimp only
  rw [hF]
  intro z
  let K := closedBall z 1
  have hK : IsCompact K := isCompact_closedBall z 1
  obtain ⟨a,ha,hA⟩ := framed_parabolic_lower_end_bound Γ l B x K hK C hC hPar hDeck
  obtain ⟨ε,hε,hGap⟩ := shift_upstairs_displacement Γ l K hK
  let G := B*unipotent 1*B⁻¹
  have hG : (QuotientGroup.mk G:PSL2) ≠ 1 := by
    intro h
    have hEq := congrArg (fun g : PSL2 => (QuotientGroup.mk B)⁻¹*g*QuotientGroup.mk B) h
    rw [show (QuotientGroup.mk G:PSL2) = (QuotientGroup.mk B)*QuotientGroup.mk (unipotent 1)*
      (QuotientGroup.mk B)⁻¹ by simp only [G,QuotientGroup.mk_mul,QuotientGroup.mk_inv]] at hEq
    exact unipotent_one_nonidentity (by simpa [mul_assoc] using hEq)
  have hUpper (γ : l.group) (w : ℍ) (hw : γ • (B • w) ∈ K) : w.im ≤ 1/ε := by
    have he := hGap G hHigh hG γ (B • w) hw
    rw [framed_shift_displacement B (unipotent 1) w] at he
    have h := he.trans (unipotent_displacement_le 1 w)
    rw [abs_one,le_div_iff₀ w.im_pos] at h
    exact (le_div_iff₀ hε).mpr (by nlinarith only [h])
  have hFinite := finite_translates_of_vertical_height_bounds l.group B x K hK a (1/ε) ha
    (fun γ w hw hwK => ⟨hA γ w hw hwK,hUpper γ w hwK⟩)
  refine ⟨ball z 1,ball_mem_nhds z zero_lt_one,hFinite.subset ?_⟩
  rintro γ ⟨w,hw,hwB⟩
  exact ⟨w,hw,mem_closedBall.mpr (mem_ball.mp hwB).le⟩


private theorem actual_opening_target_right_lower_parabolic
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d : ℝ} (hd : 0 < d) :
    let H := (openingFoldSurfaceGroup R.geometry.atlas d hd.le).val.group
    ∃ C : SL(2,ℝ), C 0 1 = 0 ∧ IsParabolicPSL (QuotientGroup.mk C) ∧
      (QuotientGroup.mk (unipotent 1*C*(unipotent 1)⁻¹):PSL2) ∈ H := by
  let D := R.geometry.atlas
  let H := (openingFoldSurfaceGroup D d hd.le).val.group
  let A := openingMatrix d
  let J := unipotent 1
  let M := J⁻¹*A
  obtain ⟨P,hP,hPar,hFix⟩ := actual_opening_origin_parabolic_at_zero t R d hd.le
  have hM : M 0 1 = 0 := by
    have hJi : J⁻¹.val = (!![1,-1;0,1]:Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [idealFrame_inverse_val]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [J,unipotent]
    change (J⁻¹.val * (!![1+d,1;d,1]:Matrix (Fin 2) (Fin 2) ℝ)) 0 1 = 0
    rw [hJi]
    norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  let C := M*P*M⁻¹
  have hC : C 0 1 = 0 := by
    have hInv : M⁻¹ 0 1 = 0 := by
      rw [idealFrame_inverse_val]
      simp [hM]
    have hProd (U V : SL(2,ℝ)) (hu : U 0 1=0) (hv : V 0 1=0) : (U*V) 0 1=0 := by
      change (U.val*V.val) 0 1 = 0
      simp [Matrix.mul_apply,Fin.sum_univ_two,hu,hv]
    exact hProd _ _ (hProd M P hM hFix) hInv
  have hCP : IsParabolicPSL (QuotientGroup.mk C) := by
    rw [show C = M*P*M⁻¹ from rfl,QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv]
    exact parabolic_conjugate _ _ hPar
  refine ⟨C,hC,hCP,?_⟩
  have hEx : J*C*J⁻¹ = A*P*A⁻¹ := by
    dsimp only [C,M]
    group
  have hA : (QuotientGroup.mk A:PSL2) ∈ H := by
    let v : OpeningFoldIndex t.val := ⟨rootVertex _,rfl⟩
    change (QuotientGroup.mk A:PSL2) ∈ (openingFoldHom D d).range
    refine ⟨FreeGroup.of v,?_⟩
    simp only [openingFoldHom,FreeGroup.lift_apply_of,openingFoldGenerator,v,ite_true]
    rfl
  change (QuotientGroup.mk (J*C*J⁻¹):PSL2) ∈ H
  rw [hEx,QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv]
  exact H.mul_mem (H.mul_mem hA hP) (H.inv_mem hA)

/-- The right side of the actual target has locally finite translates.
Its lower end is an actual surviving cusp. At the upper end the
height bound on the whole actual core forces escape from compacts. -/
theorem actual_opening_target_right_vertical_side_locallyFinite
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d : ℝ} (hd : 0 < d) :
    let l := openingFoldCoherentLift R.geometry.atlas d hd.le
    LocallyFinite (fun γ : l.group => (fun z : ℍ => γ • z) '' {z : ℍ | z.re = 1}) := by
  let D := R.geometry.atlas
  let Γ := openingFoldSurfaceGroup D d hd.le
  let l := openingFoldCoherentLift D d hd.le
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let C := CoreCover.coreDomain (Deck Γ)
  let A := openingMatrix d
  let hA := openingMatrix_hyperbolic hd
  let a := hyperbolicAxis A hA
  let o := a 0
  have hoAx : o ∈ axisSet (QuotientGroup.mk A) := by
    rw [axisSet_eq_range _ a (isometry_hyperbolicAxis A hA) _
      (translationLength_pos A hA) (hyperbolicAxis_translates A hA)]
    exact mem_range_self 0
  have hoCl : o ∈ closure C := (actual_opened_target_axis_on_convex_core_frontier D hd hoAx).1
  rw [(CoreCover.coreDomain_closed (Deck Γ)).closure_eq] at hoCl
  have ho : o ∈ C := hoCl
  have hI : Invariant l.group C := WP.V5.Stage1.FGCore.core_invariant (Deck Γ) l
  have hR : 0 < openingAxisRadius d := by unfold openingAxisRadius; positivity
  obtain ⟨P,hP,hPar,hDeck⟩ := actual_opening_target_right_lower_parabolic t R hd
  dsimp only
  intro z
  let K := closedBall z 1
  have hK : IsCompact K := isCompact_closedBall z 1
  obtain ⟨r,hr,hKr⟩ := hK.isBounded.subset_closedBall_lt (0:ℝ) o
  have hDc : (QuotientGroup.mk (((1:SL(2,ℝ))*unipotent 1)*P*
        ((1:SL(2,ℝ))*unipotent 1)⁻¹):PSL2) ∈ Γ.val.group := by
    simpa only [one_mul] using hDeck
  obtain ⟨b,hb,hLower⟩ := framed_parabolic_lower_end_bound Γ l 1 1 K hK P hP hPar hDc
  have hUpper (γ : l.group) (w : ℍ) (hw : γ • w ∈ K) :
      w.im ≤ openingAxisRadius d * Real.exp r := by
    let u := γ⁻¹ • o
    have hu : u ∈ C := hI γ⁻¹ o ho
    have huHalf := actual_opened_core_subset_target_half_disk D hd hu
    change d*(u.re^2+u.im^2-u.re)-1 ≤ 0 at huHalf
    have huLe : u.re^2+u.im^2-u.re ≤ 1/d := (le_div_iff₀ hd).mpr (by nlinarith only [huHalf])
    have huRad : u.im ≤ openingAxisRadius d := by
      apply (sq_le_sq₀ u.im_pos.le hR.le).mp
      rw [openingAxisRadius_sq hd]
      nlinarith only [huLe,sq_nonneg (u.re-1/2)]
    have hdu : dist w u ≤ r := by
      rw [←(OrbitSurface.isometry_action l.group γ).dist_eq,show γ • u = o by
        rw [show u = γ⁻¹ • o from rfl,smul_inv_smul]]
      exact hKr hw
    have hl := UpperHalfPlane.dist_log_im_le w u
    rw [Real.dist_eq] at hl
    have hlog : Real.log w.im ≤ Real.log (openingAxisRadius d)+r := by
      linarith only [(le_abs_self _).trans (hl.trans hdu),Real.log_le_log u.im_pos huRad]
    have h := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_add,Real.exp_log w.im_pos,Real.exp_log hR] at h
  have hFinite := finite_translates_of_vertical_height_bounds l.group 1 1 K hK b
    (openingAxisRadius d*Real.exp r) hb (fun γ w hw hk => by
      have hk' : γ • w ∈ K := by simpa only [one_smul] using hk
      exact ⟨hLower γ w hw hk,hUpper γ w hk'⟩)
  refine ⟨ball z 1,ball_mem_nhds z zero_lt_one,hFinite.subset ?_⟩
  rintro γ ⟨w,hw,hwB⟩
  exact ⟨w,by simpa only [one_smul,Set.image_id'] using hw,mem_closedBall.mpr (mem_ball.mp hwB).le⟩


private theorem frontier_open_real_lower (f : ℍ → ℝ) (hf : Continuous f) (hO : IsOpenMap f)
    (x : ℝ) : frontier (f ⁻¹' Iio x) = {z : ℍ | f z = x} := by
  rw [←hO.preimage_frontier_eq_frontier_preimage hf,frontier_Iio]
  rfl

private theorem frontier_open_real_upper (f : ℍ → ℝ) (hf : Continuous f) (hO : IsOpenMap f)
    (x : ℝ) : frontier (f ⁻¹' Ioi x) = {z : ℍ | f z = x} := by
  rw [←hO.preimage_frontier_eq_frontier_preimage hf,frontier_Ioi]
  rfl

/-- Both signs of every actual terminal fold have locally finite
physical sides, with exactly the opened deck translations. -/
theorem actual_opening_fold_sides_locallyFinite
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d : ℝ} (hd : 0 < d)
    (v : OpeningFoldIndex t.val) (s : Bool) :
    let D := R.geometry.atlas
    let l := openingFoldCoherentLift D d hd.le
    LocallyFinite (fun γ : l.group => (fun z : ℍ => γ • z) '' frontier (openingFoldExterior D d v s)) := by
  let D := R.geometry.atlas
  let l := openingFoldCoherentLift D d hd.le
  dsimp only
  by_cases hv : v.val = rootVertex _
  · rw [openingFoldExterior,ite_eq_left hv]
    cases s
    · let A := openingMatrix d
      let η : l.group := ⟨A,opened_target_generator_in_coherent_lift D d hd.le⟩
      let f : ℍ → ℝ := fun z => (A • z).re
      let S : Set ℍ := {z | z.re = 1}
      have hF : Continuous f := UpperHalfPlane.continuous_re.comp (continuous_const_smul A)
      have hO : IsOpenMap f := UpperHalfPlane.isOpenMap_re.comp (Homeomorph.smul A).isOpenMap
      have hE : {z : ℍ | d*(z.re^2+z.im^2)+z.re < 0} = f ⁻¹' Iio 1 := by
        ext z
        change d*(z.re^2+z.im^2)+z.re < 0 ↔ (A • z).re < 1
        exact (opening_matrix_strict_left_side d z).symm
      change LocallyFinite (fun γ : l.group => (fun z : ℍ => γ • z) ''
        frontier {z : ℍ | d*(z.re^2+z.im^2)+z.re < 0})
      rw [hE,frontier_open_real_lower f hF hO]
      have hSide : {z : ℍ | f z = 1} = (fun z : ℍ => η⁻¹ • z) '' S := by
        ext z
        constructor
        · intro hz
          exact ⟨η • z,hz,inv_smul_smul η z⟩
        · rintro ⟨w,hw,rfl⟩
          change (η • (η⁻¹ • w)).re = 1
          rwa [smul_inv_smul]
      rw [hSide]
      have hEq : (fun γ : l.group => (fun z : ℍ => γ • z) '' ((fun z : ℍ => η⁻¹ • z) '' S)) =
          (fun γ : l.group => (fun z : ℍ => (γ*η⁻¹) • z) '' S) := by
        funext γ
        rw [Set.image_image]
        simp only [mul_smul]
      rw [hEq]
      exact (actual_opening_target_right_vertical_side_locallyFinite t R hd).comp_injective
        (g:=fun γ : l.group => γ*η⁻¹) (fun _ _ h => mul_right_cancel h)
    · change LocallyFinite (fun γ : l.group => (fun z : ℍ => γ • z) '' frontier (UpperHalfPlane.re ⁻¹' Ioi 1))
      rw [frontier_open_real_upper _ UpperHalfPlane.continuous_re UpperHalfPlane.isOpenMap_re]
      exact actual_opening_target_right_vertical_side_locallyFinite t R hd
  · rcases v with ⟨⟨p,hp⟩,hLeaf⟩
    cases p with
    | none => exact (hv rfl).elim
    | some p =>
      rw [openingFoldExterior,ite_eq_right hv]
      let w := addressVertex (.inl t.val) p hp
      let j : Fin 3 := if s then 1 else 2
      change LocallyFinite (fun γ : l.group => (fun z : ℍ => γ • z) ''
        frontier ((fun z : ℍ => D.chart w • z) '' developedSideExterior j))
      have hFr := (Homeomorph.smul (D.chart w)).image_frontier (developedSideExterior j)
      change (fun z : ℍ => D.chart w • z) '' frontier (developedSideExterior j) =
        frontier ((fun z : ℍ => D.chart w • z) '' developedSideExterior j) at hFr
      rw [←hFr]
      have hp' : IsLeaf (.inl t.val) w := hLeaf
      cases s
      · have hOld : developedSideExterior j = UpperHalfPlane.re ⁻¹' Iio 0 := by
          ext z
          rw [developed_side_exterior_iff]
          norm_num [j]
        rw [hOld,frontier_open_real_lower _ UpperHalfPlane.continuous_re UpperHalfPlane.isOpenMap_re]
        simpa using actual_opening_non_target_vertical_sides_locallyFinite t R d hd.le p hp hp' (0:Fin 2)
      · have hOld : developedSideExterior j = UpperHalfPlane.re ⁻¹' Ioi 1 := by
          ext z
          rw [developed_side_exterior_iff]
          norm_num [j]
        rw [hOld,frontier_open_real_upper _ UpperHalfPlane.continuous_re UpperHalfPlane.isOpenMap_re]
        simpa using actual_opening_non_target_vertical_sides_locallyFinite t R d hd.le p hp hp' (1:Fin 2)


private theorem volume_translate_opening_side (B : SL(2,ℝ)) (S : Set ℍ)
    (hS : MeasurableSet S) : volume ((fun z : ℍ => B • z) '' S) = volume S := by
  have hM : MeasurePreserving (fun z : ℍ => B⁻¹ • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ B⁻¹) volume
  have hEq : (fun z : ℍ => B • z) '' S = (fun z : ℍ => B⁻¹ • z) ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      change B⁻¹ • (B • w) ∈ S
      rwa [inv_smul_smul]
    · intro hz
      exact ⟨B⁻¹ • z,hz,smul_inv_smul _ _⟩
  rw [hEq]
  exact hM.measure_preimage hS.nullMeasurableSet

/-- Every actual physical paired side has zero hyperbolic area. -/
theorem actual_opening_fold_side_volume_zero {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (v : OpeningFoldIndex t) (s : Bool) :
    volume (frontier (openingFoldExterior D d v s)) = 0 := by
  by_cases hv : v.val = rootVertex _
  · rw [openingFoldExterior,ite_eq_left hv]
    cases s
    · let A := openingMatrix d
      let f : ℍ → ℝ := fun z => (A • z).re
      have hF : Continuous f := UpperHalfPlane.continuous_re.comp (continuous_const_smul A)
      have hO : IsOpenMap f := UpperHalfPlane.isOpenMap_re.comp (Homeomorph.smul A).isOpenMap
      have hE : {z : ℍ | d*(z.re^2+z.im^2)+z.re < 0} = f ⁻¹' Iio 1 := by
        ext z
        exact (opening_matrix_strict_left_side d z).symm
      change volume (frontier {z : ℍ | d*(z.re^2+z.im^2)+z.re < 0}) = 0
      rw [hE,frontier_open_real_lower f hF hO]
      have hM : MeasurePreserving (fun z : ℍ => A • z) volume volume :=
        measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ A) volume
      change volume ((fun z : ℍ => A • z) ⁻¹' {z : ℍ | z.re = 1}) = 0
      rw [hM.measure_preimage ((isClosed_eq UpperHalfPlane.continuous_re continuous_const).measurableSet.nullMeasurableSet)]
      exact volume_vertical_line 1
    · change volume (frontier (UpperHalfPlane.re ⁻¹' Ioi 1)) = 0
      rw [frontier_open_real_upper _ UpperHalfPlane.continuous_re UpperHalfPlane.isOpenMap_re]
      exact volume_vertical_line 1
  · rw [openingFoldExterior,ite_eq_right hv]
    let j : Fin 3 := if s then 1 else 2
    obtain ⟨B,hB⟩ := QuotientGroup.mk_surjective (D.chart v.val)
    have he : (fun z : ℍ => D.chart v.val • z) = fun z => B • z := by
      funext z
      rw [←hB,mk_smul]
    change volume (frontier ((fun z : ℍ => D.chart v.val • z) '' developedSideExterior j)) = 0
    rw [he]
    have hFr := (Homeomorph.smul B).image_frontier (developedSideExterior j)
    change (fun z : ℍ => B • z) '' frontier (developedSideExterior j) =
      frontier ((fun z : ℍ => B • z) '' developedSideExterior j) at hFr
    rw [←hFr,volume_translate_opening_side B _ isClosed_frontier.measurableSet]
    cases s
    · have hOld : developedSideExterior j = UpperHalfPlane.re ⁻¹' Iio 0 := by
        ext z
        rw [developed_side_exterior_iff]
        norm_num [j]
      rw [hOld,frontier_open_real_lower _ UpperHalfPlane.continuous_re UpperHalfPlane.isOpenMap_re]
      exact volume_vertical_line 0
    · have hOld : developedSideExterior j = UpperHalfPlane.re ⁻¹' Ioi 1 := by
        ext z
        rw [developed_side_exterior_iff]
        norm_num [j]
      rw [hOld,frontier_open_real_upper _ UpperHalfPlane.continuous_re UpperHalfPlane.isOpenMap_re]
      exact volume_vertical_line 1

end WP.V5.Brownian.BC.OpeningHead
