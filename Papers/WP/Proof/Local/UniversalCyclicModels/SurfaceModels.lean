import Papers.WP.Proof.Local.UniversalCyclicModels.MatrixNormal
import Papers.WP.Proof.Spectral.Funnel.Cuffs.ActualCuffPrimitivity

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CyclicModels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.CosetUnfolding
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelCuffProof

lemma reframedSurface_group_map (Gamma : SurfaceGroup) (q : PSL2) :
    (reframedSurface Gamma q⁻¹).val.group=Gamma.val.group.map (MulAut.conj q).toMonoidHom := by
  ext a
  change q⁻¹*a*(q⁻¹)⁻¹∈Gamma.val.group ↔ ∃ b,b∈Gamma.val.group ∧ q*b*q⁻¹=a
  constructor
  · intro ha
    refine ⟨q⁻¹*a*q,by simpa only [inv_inv] using ha,?_⟩
    group
  · rintro ⟨b,hb,rfl⟩
    simpa only [inv_inv,inv_mul_cancel_left,mul_assoc,mul_inv_cancel_right,inv_mul_cancel,mul_one] using hb

lemma subgroup_cyclic_group (Gamma : SurfaceGroup) (c : Deck Gamma) :
    (subgroupSurface Gamma (Subgroup.zpowers c)).val.group=Subgroup.zpowers (c:PSL2) :=
  Gamma.val.group.subtype.map_zpowers c

/-- A witnessed discrete TF cyclic group is constructed on the literal
subgroup, with no separately chosen metric, area or observable. -/
def literalCyclicSurface (g : PSL2) (hg : ∃ Gamma : SurfaceGroup,Gamma.val.group=Subgroup.zpowers g) : SurfaceGroup :=
  hg.choose

@[simp] theorem literalCyclicSurface_group (g : PSL2)
    (hg : ∃ Gamma : SurfaceGroup,Gamma.val.group=Subgroup.zpowers g) :
    (literalCyclicSurface g hg).val.group=Subgroup.zpowers g := hg.choose_spec

lemma exists_cyclic_surface_of_conjugacy (Gamma : SurfaceGroup) (c : Deck Gamma)
    (g q : PSL2) (hq : q*(c:PSL2)*q⁻¹=g ∨ q*(c:PSL2)*q⁻¹=g⁻¹) :
    ∃ Delta : SurfaceGroup,Delta.val.group=Subgroup.zpowers g := by
  refine ⟨reframedSurface (subgroupSurface Gamma (Subgroup.zpowers c)) q⁻¹,?_⟩
  rw [reframedSurface_group_map,subgroup_cyclic_group,MonoidHom.map_zpowers]
  change Subgroup.zpowers (q*(c:PSL2)*q⁻¹)=Subgroup.zpowers g
  rcases hq with hq|hq
  · rw [hq]
  · rw [hq,Subgroup.zpowers_inv]

lemma exists_parabolic_model :
    ∃ Gamma : SurfaceGroup,Gamma.val.group=Subgroup.zpowers (projectSL (unipotent 1)) := by
  let Gamma:=parabolicSurfaceGroup 3 (by norm_num)
  let c : Deck Gamma:=⟨projectSL (parabolicA 3),(actual_A_primitive 3 (by norm_num)).1⟩
  obtain ⟨q,hq⟩:=parabolic_normal_form (c:PSL2) (actual_A_primitive 3 (by norm_num)).2.1
    ⟨parabolicA 3,rfl,by norm_num [parabolicA,Matrix.trace_fin_two]⟩
  exact exists_cyclic_surface_of_conjugacy Gamma c _ q hq

/-- The actual complete standard cusp cylinder <z↦z+1>\H². -/
def parabolicModel : SurfaceGroup := literalCyclicSurface _ exists_parabolic_model

@[simp] theorem parabolicModel_group :
    parabolicModel.val.group=Subgroup.zpowers (projectSL (unipotent 1)) :=
  literalCyclicSurface_group _ _

lemma waist_product_traceLength (L : ℝ) (hL : 0<L) :
    let A:=parabolicA (2*Real.cosh (L/4))*parabolicB (2*Real.cosh (L/4))
    2 < |Matrix.trace A.val| ∧ traceLength A=L := by
  intro A
  have ht : Matrix.trace A.val= -(2*Real.cosh (L/2)) := by
    have hc:=Real.cosh_two_mul (L/4)
    have hi:=Real.cosh_sq_sub_sinh_sq (L/4)
    rw [show 2*(L/4)=L/2 by ring] at hc
    dsimp [A]
    norm_num [parabolicA,parabolicB,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
    nlinarith
  have hc : 1<Real.cosh (L/2):=Real.one_lt_cosh.mpr (by linarith)
  have hh : |Matrix.trace A.val|=2*Real.cosh (L/2) := by rw [ht,abs_neg,abs_of_pos (by positivity)]
  refine ⟨by rw [hh];linarith,?_⟩
  unfold traceLength
  rw [hh,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),Real.arcosh_cosh (by linarith)]
  ring

lemma exists_hyperbolic_model (L : ℝ) (hL : 0<L) :
    ∃ Gamma : SurfaceGroup,Gamma.val.group=Subgroup.zpowers (projectSL (diagonal L)) := by
  let w:=2*Real.cosh (L/4)
  let Gamma:=parabolicSurfaceGroup w (source_waist_parameter_gt_two L hL)
  let A:=parabolicA w*parabolicB w
  let c : Deck Gamma:=⟨projectSL A,(actual_AB_primitive w (source_waist_parameter_gt_two L hL)).1⟩
  obtain ⟨hA,hlen⟩:=waist_product_traceLength L hL
  obtain ⟨P,hP|hP⟩:=normal_form A hA
  · apply exists_cyclic_surface_of_conjugacy Gamma c _ (projectSL P)⁻¹
    left
    change (projectSL P)⁻¹*projectSL A*((projectSL P)⁻¹)⁻¹=_
    rw [hP,projectSL_conjugate,hlen]
    group
  · apply exists_cyclic_surface_of_conjugacy Gamma c _ (projectSL P)⁻¹
    left
    change (projectSL P)⁻¹*projectSL A*((projectSL P)⁻¹)⁻¹=_
    rw [hP,projectSL_neg,projectSL_conjugate,hlen]
    group

/-- The actual complete standard hyperbolic cylinder of physical waist L. -/
def hyperbolicModel (L : ℝ) (hL : 0<L) : SurfaceGroup :=
  literalCyclicSurface _ (exists_hyperbolic_model L hL)

@[simp] theorem hyperbolicModel_group (L : ℝ) (hL : 0<L) :
    (hyperbolicModel L hL).val.group=Subgroup.zpowers (projectSL (diagonal L)) :=
  literalCyclicSurface_group _ _

end WP.V5.Stage1.CyclicModels
