import Papers.WP.Proof.Geometry.ActualPantsGeneratingPair.Primitives
import Papers.WP.Proof.Geometry.CollarEndpointMatrix
import Papers.WP.Proof.Geometry.SemiIdealGeodesics

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.PantsWaistAnchor
open Set WP.V5.Task2.CriticalMoving WP.V5.Stage1.PantsGeneratingPair
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar

lemma source_endpoints_order (s:ℝ) (hs:0<s) : Real.exp (-s/4)<Real.exp (s/4) := by
  exact Real.exp_lt_exp.mpr (by linarith)

/-- The physical AB waist has an explicit CONTINUOUS frame, with its
actual negative SL sign retained. This is a literal matrix identity. -/
theorem actual_AB_endpoint_frame (s:ℝ) (hs:0<s) :
    generatingWord (2*Real.cosh (s/4)) 1=
      -endpointTranslation (Real.exp (-s/4)) (Real.exp (s/4)) (source_endpoints_order s hs) s := by
  have ha : 0<Real.exp (s/4):=Real.exp_pos _
  have hneq : Real.exp (s/4)-Real.exp (-s/4)≠0:=(sub_pos.mpr (source_endpoints_order s hs)).ne'
  have hhalf : Real.exp (s/2)=Real.exp (s/4)^2 := by
    rw [show s/2=s/4+s/4 by ring,Real.exp_add,pow_two]
  have hneg : Real.exp (-s/4)=(Real.exp (s/4))⁻¹ := by
    rw [show -s/4= -(s/4) by ring,Real.exp_neg]
  apply Subtype.ext
  rw [show (generatingWord (2*Real.cosh (s/4)) 1).val=
      (parabolicA (2*Real.cosh (s/4))*parabolicB (2*Real.cosh (s/4))).val by simp only [generatingWord,pow_one]]
  change (parabolicA (2*Real.cosh (s/4))).val*(parabolicB (2*Real.cosh (s/4))).val=
      -(endpointTranslation (Real.exp (-s/4)) (Real.exp (s/4)) (source_endpoints_order s hs) s).val
  rw [endpointTranslation_val]
  have hc : 2*Real.cosh (s/4)=Real.exp (s/4)+(Real.exp (s/4))⁻¹ := by
    rw [Real.cosh_eq,Real.exp_neg]
    ring
  have hc2 : Real.cosh (s/2)=(Real.exp (s/4)^2+(Real.exp (s/4)^2)⁻¹)/2 := by
    rw [Real.cosh_eq,Real.exp_neg,hhalf]
  have hs2 : Real.sinh (s/2)=(Real.exp (s/4)^2-(Real.exp (s/4)^2)⁻¹)/2 := by
    rw [Real.sinh_eq,Real.exp_neg,hhalf]
  have hgap : Real.exp (s/4)-(Real.exp (s/4))⁻¹≠0:=by rwa [hneg] at hneq
  rw [hc,hc2,hs2,hneg]
  change !![1,Real.exp (s/4)+(Real.exp (s/4))⁻¹;0,1]*
      !![1,0;-(Real.exp (s/4)+(Real.exp (s/4))⁻¹),1]=_
  generalize he:Real.exp (s/4)=x at *
  have ha1 : 1<x := by
    rw [←he]
    exact Real.one_lt_exp_iff.mpr (by linarith)
  have hpow : -1+x^2≠0:=by nlinarith
  ext i j
  fin_cases i <;> fin_cases j
  all_goals norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  all_goals field_simp [ha.ne',hgap]
  all_goals ring_nf
  all_goals field_simp [hpow]
  all_goals ring

end WP.V5.Stage1.PantsWaistAnchor
