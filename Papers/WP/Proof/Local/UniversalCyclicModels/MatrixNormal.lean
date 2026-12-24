import Papers.WP.Proof.Local.CyclicTupleUnfolding.FibreConjugacy
import Papers.WP.Proof.Spectral.Funnel.PairNormalization.TwoParabolicNormalization

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CyclicModels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ParabolicPairProof

abbrev projectSL : SL(2,ℝ) →* PSL2 := QuotientGroup.mk' _

lemma projectSL_neg (A : SL(2,ℝ)) : projectSL (-A)=projectSL A := by
  apply pslToIsometryHom_injective
  apply IsometryEquiv.ext
  intro z
  change (-A) • z=A • z
  exact UpperHalfPlane.neg_smul A z

lemma projectSL_conjugate (P A : SL(2,ℝ)) :
    projectSL (P*A*P⁻¹)=projectSL P*projectSL A*(projectSL P)⁻¹ := by simp only [map_mul,map_inv]

/-- One actual PSL conjugator normalizes an axial element at its physical
positive period. The central sign of a chosen SL lift disappears only in PSL. -/
theorem axial_period_normal_form (g : PSL2) (a : ℝ→ℍ) (ha : Isometry a)
    (L : ℝ) (hL : 0<L) (ht : ∀ t,g • a t=a (t+L)) :
    ∃ C : PSL2,C*g*C⁻¹=projectSL (diagonal L) := by
  obtain ⟨A,rfl⟩:=QuotientGroup.mk_surjective g
  have hA:=hyperbolic_of_positive_axis A a ha L hL ht
  have hlen : traceLength A=L := by
    rw [←translationLength_eq_traceLength A hA]
    exact (WP.Geometry.HyperbolicModel.Axial.Uniqueness.period_eq_translationLength A a ha L hL ht).symm
  obtain ⟨P,hP|hP⟩:=normal_form A hA
  · refine ⟨(projectSL P)⁻¹,?_⟩
    change (projectSL P)⁻¹*projectSL A*((projectSL P)⁻¹)⁻¹=_
    rw [hP,projectSL_conjugate,hlen]
    group
  · refine ⟨(projectSL P)⁻¹,?_⟩
    change (projectSL P)⁻¹*projectSL A*((projectSL P)⁻¹)⁻¹=_
    rw [hP,projectSL_neg,projectSL_conjugate,hlen]
    group

/-- A nontrivial actual parabolic cyclic generator is normalized up to
inverse, retaining BOTH primitive orientations without an extra factor. -/
theorem parabolic_normal_form (g : PSL2) (hg : g≠1)
    (hpar : ∃ A : SL(2,ℝ),projectSL A=g ∧ |Matrix.trace A.val|=2) :
    ∃ C : PSL2,C*g*C⁻¹=projectSL (unipotent 1) ∨
      C*g*C⁻¹=(projectSL (unipotent 1))⁻¹ := by
  obtain ⟨A,hgA,habs⟩:=hpar
  have hB : ∃ B : SL(2,ℝ),projectSL B=g ∧ Matrix.trace B.val=2 := by
    by_cases hp : 0≤Matrix.trace A.val
    · exact ⟨A,hgA,by rwa [abs_of_nonneg hp] at habs⟩
    · refine ⟨-A,(projectSL_neg A).trans hgA,?_⟩
      change Matrix.trace (-A.val)=2
      rw [Matrix.trace_neg]
      rwa [abs_of_neg (lt_of_not_ge hp)] at habs
  obtain ⟨B,hgB,htr⟩:=hB
  obtain ⟨P,s,hP⟩:=normal_form_trace_two B htr
  have hs : s≠0 := by
    intro he
    apply hg
    rw [←hgB,hP,he]
    have hh : unipotent 0=(1:SL(2,ℝ)) := by ext i j;fin_cases i <;>fin_cases j <;>norm_num [unipotent]
    rw [hh,mul_one,mul_inv_cancel,map_one]
  let r:=Real.sqrt (1/|s|)
  have hr : 0<r := Real.sqrt_pos.mpr (by positivity)
  have hrs : r^2=1/|s| := Real.sq_sqrt (by positivity)
  let D:=diagonalPair r r⁻¹ (mul_inv_cancel₀ hr.ne')
  have hd : D*unipotent s*D⁻¹=unipotent (r^2*s) := dilation_conjugate_A r hr.ne' s
  refine ⟨projectSL (D*P⁻¹),?_⟩
  have he : projectSL (D*P⁻¹)*g*(projectSL (D*P⁻¹))⁻¹=projectSL (unipotent (r^2*s)) := by
    rw [←hgB,hP,projectSL_conjugate,←hd]
    simp only [map_mul,map_inv]
    group
  rw [he,hrs]
  by_cases hp : 0<s
  · left
    congr 2
    rw [abs_of_pos hp]
    field_simp
  · right
    have hn : s<0:=lt_of_le_of_ne (le_of_not_gt hp) hs
    have he : (1/|s|)*s= -1 := by rw [abs_of_neg hn];field_simp
    rw [he]
    change projectSL (parabolicA (-1))=(projectSL (parabolicA 1))⁻¹
    rw [←parabolicA_inv,map_inv]

end WP.V5.Stage1.CyclicModels
