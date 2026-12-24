import Papers.WP.Proof.Local.CutNielsen.ExteriorArea
import Papers.WP.Proof.Geometry.HyperbolicAxisClassification
import Papers.WP.Proof.Geometry.PoincareNearBoundary

/-! A cofinite torsion-free PSL quotient contains an actual axial element.
The elementary obstruction is an embedded vertical strip of infinite area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.CutNielsen

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.CompactTopology WP.V5.RootedHolonomy.PositiveFrame
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicBoundary

private abbrev projectSL : SL(2,ℝ) →* PSL2 := QuotientGroup.mk' _

private theorem projectSL_neg (A : SL(2,ℝ)) : projectSL (-A) = projectSL A := by
  apply pslToIsometryHom_injective
  apply IsometryEquiv.ext
  intro z
  change (-A) • z = A • z
  exact UpperHalfPlane.neg_smul A z

private theorem trace_unipotent_mul (t : ℝ) (A : SL(2,ℝ)) :
    Matrix.trace (unipotent t*A).val = Matrix.trace A.val + t*A 1 0 := by
  change Matrix.trace ((unipotent t).val*A.val) = _
  norm_num [unipotent,Matrix.trace_fin_two,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  ring

private theorem inverse_unipotent (s : ℝ) : (unipotent s)⁻¹ = unipotent (-s) := by
  apply Subtype.ext
  change Matrix.adjugate (unipotent s).val = (unipotent (-s)).val
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.adjugate_fin_two,unipotent]

private theorem upper_parabolic_is_horizontal (A : SL(2,ℝ))
    (hLower : A 1 0=0) (hTr : |Matrix.trace A.val|=2) :
    ∃ a : ℝ, ∀ z : ℍ, A • z = a +ᵥ z := by
  have hdet : A 0 0*A 1 1=1 := by
    simpa only [Matrix.det_fin_two,hLower,mul_zero,sub_zero] using A.property
  rcases (abs_eq (by norm_num : (0:ℝ)≤2)).mp hTr with hp | hn
  · have ht : A 0 0 + A 1 1=2 := by simpa only [Matrix.trace_fin_two] using hp
    have ha : A 0 0=1 := by
      nlinarith only [hdet,ht,sq_nonneg (A 0 0-1),congrArg (fun x : ℝ => x*A 0 0) ht]
    have hd : A 1 1=1 := by linarith only [ha,ht]
    have hMat : A = unipotent (A 0 1) := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [unipotent,ha,hd,hLower]
    exact ⟨A 0 1,fun z => hMat.symm ▸ unipotent_smul _ z⟩
  · have ht : A 0 0 + A 1 1= -2 := by simpa only [Matrix.trace_fin_two] using hn
    have ha : A 0 0= -1 := by
      nlinarith only [hdet,ht,sq_nonneg (A 0 0+1),congrArg (fun x : ℝ => x*A 0 0) ht]
    have hd : A 1 1= -1 := by linarith only [ha,ht]
    have hMat : A = -(unipotent (-(A 0 1))) := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [unipotent,ha,hd,hLower]
    refine ⟨-(A 0 1),fun z => ?_⟩
    calc
      A • z = (-unipotent (-(A 0 1))) • z := congrArg (fun M : SL(2,ℝ) => M • z) hMat
      _ = unipotent (-(A 0 1)) • z := UpperHalfPlane.neg_smul (unipotent (-(A 0 1))) z
      _ = _ := unipotent_smul (-(A 0 1)) z

private theorem no_axial_deck_is_horizontal (Gamma : SurfaceGroup)
    (hNo : ∀ g : Deck Gamma, ¬ IsAxial (g : PSL2)) :
    ∃ P : SL(2,ℝ), ∀ g : Deck Gamma, ∃ a : ℝ, ∀ z : ℍ,
      (g : PSL2) • (P • z) = P • (a +ᵥ z) := by
  let := WP.V5.Local.UniformPrimitiveProof.free_psl_of_discrete_torsionFree
    Gamma.val.group Gamma.property.2
  have hAll (A : SL(2,ℝ)) (hA : projectSL A ∈ Gamma.val.group) :
      |Matrix.trace A.val| = 2 := by
    refine le_antisymm (le_of_not_gt fun h => hNo ⟨_,hA⟩ ((isAxial_mk_iff A).mpr h))
      (abs_trace_ge_two_of_free Gamma.val.group A hA)
  by_cases hTriv : ∀ g : Deck Gamma, g=1
  · exact ⟨1,fun g => ⟨0,by simp only [hTriv g,Subgroup.coe_one,one_smul,zero_vadd,implies_true]⟩⟩
  push Not at hTriv
  obtain ⟨g₀,hg₀⟩ := hTriv
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (g₀ : PSL2)
  change projectSL A = (g₀ : PSL2) at hA
  have hAIn : projectSL A ∈ Gamma.val.group := hA.symm ▸ g₀.property
  obtain ⟨B,hB,hb⟩ : ∃ B : SL(2,ℝ), projectSL B = (g₀ : PSL2) ∧ Matrix.trace B.val=2 := by
    rcases (abs_eq (by norm_num : (0:ℝ)≤2)).mp (hAll A hAIn) with hp | hn
    · exact ⟨A,hA,hp⟩
    · refine ⟨-A,(projectSL_neg A).trans hA,?_⟩
      change Matrix.trace (-A.val) = 2
      rw [Matrix.trace_neg,hn]
      norm_num
  obtain ⟨P,s,hN⟩ := normal_form_trace_two B hb
  have hs : s ≠ 0 := by
    intro h
    have h0 : unipotent 0 = (1:SL(2,ℝ)) := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [unipotent]
    rw [hN,h,h0,mul_one,mul_inv_cancel,map_one] at hB
    exact hg₀ (Subtype.ext hB.symm)
  refine ⟨P,fun g => ?_⟩
  obtain ⟨D,hD⟩ := QuotientGroup.mk_surjective (g : PSL2)
  change projectSL D = (g : PSL2) at hD
  let M := P⁻¹*D*P
  have hTranslate (E : SL(2,ℝ)) (hE : projectSL (P*E*P⁻¹) ∈ Gamma.val.group) :
      |Matrix.trace E.val| = 2 := by
    rw [← trace_conjugate E P]
    exact hAll _ hE
  have hTr := hTranslate M (by
    rw [show P*M*P⁻¹ = D by dsimp only [M]; group,hD]
    exact g.property)
  have hPlus := hTranslate (unipotent s*M) (by
    rw [show P*(unipotent s*M)*P⁻¹ = B*D by rw [hN]; dsimp only [M]; group,
      map_mul,hB,hD]
    exact Gamma.val.group.mul_mem g₀.property g.property)
  have hMinus := hTranslate (unipotent (-s)*M) (by
    rw [show P*(unipotent (-s)*M)*P⁻¹ = B⁻¹*D by
          rw [←inverse_unipotent,hN]
          dsimp only [M]
          group,map_mul,map_inv,hB,hD]
    exact Gamma.val.group.mul_mem (Gamma.val.group.inv_mem g₀.property) g.property)
  rw [trace_unipotent_mul] at hPlus hMinus
  have hLower : M 1 0=0 := by
    have ha := abs_le.mp hPlus.le
    have hb := abs_le.mp hMinus.le
    rcases (abs_eq (by norm_num : (0:ℝ)≤2)).mp hTr with hPos | hNeg
    · exact (mul_eq_zero.mp (by linarith only [ha.2,hb.2,hPos] : s*M 1 0=0)).resolve_left hs
    · exact (mul_eq_zero.mp (by linarith only [ha.1,hb.1,hNeg] : s*M 1 0=0)).resolve_left hs
  obtain ⟨a,ha⟩ := upper_parabolic_is_horizontal M hLower hTr
  refine ⟨a,fun z => ?_⟩
  rw [←hD,←ha]
  change D • (P • z)=P • (M • z)
  simp only [M,mul_smul,smul_inv_smul]

private theorem total_area_top_of_horizontal (Gamma : SurfaceGroup)
    (Q : QuotientGeometrySpecification Gamma) (P : SL(2,ℝ))
    (hHorizontal : ∀ g : Deck Gamma, ∃ a : ℝ, ∀ z : ℍ,
      (g : PSL2) • (P • z) = P • (a +ᵥ z)) :
    area Gamma univ = ⊤ := by
  let o := P • UpperHalfPlane.I
  let f : ℍ → ℍ := fun z => P • z
  let := WP.V5.Local.UniformPrimitiveProof.free_psl_of_discrete_torsionFree
    Gamma.val.group Gamma.property.2
  obtain ⟨U,hU,ho,hInj⟩ := (projection_isLocalHomeomorph Gamma).isLocallyInjective o
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hU o ho
  let S := {z : ℍ | z.re ∈ Ico (0:ℝ) r}
  let T := f '' S
  have hS : MeasurableSet S := measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable
  have hT : MeasurableSet T := (Homeomorph.smul P).measurableEmbedding.measurableSet_image.mpr hS
  have hVol : volume T = ⊤ := by
    have hVS : volume S = ⊤ := by simpa only [zero_add] using volume_full_vertical_strip 0 r hr
    have hm : MeasurePreserving f volume volume :=
      measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ P) volume
    have hh := hm.setLIntegral_comp_emb (Homeomorph.smul P).measurableEmbedding
      (fun _ => (1 : ℝ≥0∞)) S
    have hh' : volume T = volume S := by simpa only [lintegral_one,Measure.restrict_apply_univ] using hh.symm
    exact hh'.trans hVS
  have hProj : InjOn (projection Gamma) T := by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ he
    obtain ⟨g,hg⟩ := (projection_eq_iff Gamma _ _).mp he
    obtain ⟨a,ha⟩ := hHorizontal g
    have heq : a +ᵥ z=w := (isometry_smul ℍ P).injective ((ha z).symm.trans hg)
    have hRe := congrArg UpperHalfPlane.re heq
    rw [UpperHalfPlane.vadd_re] at hRe
    have hz' : z.re ∈ Ico (0:ℝ) r := hz
    have hw' : w.re ∈ Ico (0:ℝ) r := hw
    have ha' : |a|<r := abs_lt.mpr ⟨by linarith only [hRe,hz'.2,hw'.1],
      by linarith only [hRe,hz'.1,hw'.2]⟩
    have hDist : dist ((g : PSL2) • o) o ≤ |a| := by
      rw [show (g : PSL2) • o = P • (a +ᵥ UpperHalfPlane.I) from ha UpperHalfPlane.I]
      change dist (P • (a +ᵥ UpperHalfPlane.I)) (P • UpperHalfPlane.I) ≤ _
      rw [(isometry_smul ℍ P).dist_eq,dist_comm,←unipotent_smul]
      simpa using unipotent_displacement_le a UpperHalfPlane.I
    have hAt : (g : PSL2) • o = o := hInj (hBall (hDist.trans_lt ha'))
      ho ((projection_eq_iff Gamma _ _).mpr ⟨g⁻¹,inv_smul_smul (g : PSL2) o⟩)
    have hOne : g=1 := IsCancelSMul.eq_one_of_smul hAt
    simpa only [hOne,Subgroup.coe_one,one_smul] using hg
  have hMass : area Gamma (projection Gamma '' T) = ⊤ :=
    (Q.2.2.2.2.2.2.2 T hT hProj).trans hVol
  exact top_le_iff.mp (hMass ▸ measure_mono (subset_univ _))

theorem cofinite_exists_axial_deck (Gamma : SurfaceGroup)
    (Q : QuotientGeometrySpecification Gamma) (hCo : IsCofinite Gamma) :
    ∃ g : Deck Gamma, IsAxial (g : PSL2) := by
  by_contra! h
  obtain ⟨P,hP⟩ := no_axial_deck_is_horizontal Gamma h
  exact hCo.2 (total_area_top_of_horizontal Gamma Q P hP)

end WP.V5.Local.CutNielsen
