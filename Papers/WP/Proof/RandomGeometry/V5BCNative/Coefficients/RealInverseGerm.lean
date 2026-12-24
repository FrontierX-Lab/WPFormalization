import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.ActualInverseGerm
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The constructed complex inverse really restricts to the paper's original
sInf inverse on a positive real germ, with a common elementary linear bound. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis WP.V5.BC Set Filter
open scoped Topology

def scaledRealInverse (x:ℝ) : ℝ := inverseY (Real.pi^2*x)/Real.pi^2

lemma scaledRealInverse_zero : scaledRealInverse 0=0 := by
  simp only [scaledRealInverse,mul_zero,inverseY_zero_value,zero_div]

lemma scaledRealInverse_hasDerivAt_zero : HasDerivAt scaledRealInverse 1 0 := by
  have hi:HasDerivAt inverseY 1 0:=by
    simpa only [XR_zero,a_zero,inv_one] using
      (inverseY_analytic_hasDerivAt_of_lt 0 y₀_pos).2
  have hd:=((hi.comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_mul (Real.pi^2)) (by simp)).div_const (Real.pi^2))
  simp only [Function.comp_apply,id_eq,mul_one] at hd
  convert hd using 1
  · rfl
  · field_simp

lemma scaledRealInverse_root (x:ℝ) (hx:x ∈ Ico 0 criticalXi) :
    scaledRealInverse x ∈ Ico 0 criticalZ ∧ scaledInverseMap (scaledRealInverse x:ℂ)=(x:ℂ) := by
  have harg:Real.pi^2*x ∈ Ico 0 xCritical := by
    refine ⟨mul_nonneg (sq_nonneg _) hx.1,?_⟩
    have hmul:=mul_lt_mul_of_pos_left hx.2 (sq_pos_of_pos Real.pi_pos)
    have he:Real.pi^2*criticalXi=xCritical:=by rw [criticalXi];field_simp
    exact hmul.trans_eq he
  have hY:=inverseY_branch _ harg
  have hroot:scaledInverseMap (scaledRealInverse x:ℂ)=(x:ℂ) := by
    have hargC:(Real.pi:ℂ)^2*(scaledRealInverse x:ℂ)=
        (inverseY (Real.pi^2*x):ℂ) := by
      unfold scaledRealInverse
      push_cast
      field_simp
    rw [scaledInverseMap,hargC,X_real_cast,hY.2]
    push_cast
    field_simp
  refine ⟨⟨div_nonneg hY.1.1 (sq_nonneg _),?_⟩,hroot⟩
  exact (div_lt_div_iff_of_pos_right (sq_pos_of_pos Real.pi_pos)).mpr hY.1.2

lemma scaledRealInverse_pos (x:ℝ) (hx:x ∈ Ioo 0 criticalXi) : 0<scaledRealInverse x := by
  have hroot:=scaledRealInverse_root x ⟨hx.1.le,hx.2⟩
  apply lt_of_le_of_ne hroot.1.1
  intro hz
  rw [←hz,Complex.ofReal_zero,scaledInverseMap_zero] at hroot
  have he:(x:ℂ)=0:=hroot.2.symm
  have hxzero:x=0:=by exact_mod_cast he
  exact hx.1.ne' hxzero

lemma actualInverseGerm_real_right :
    ∀ᶠ x:ℝ in 𝓝[>] 0,
      actualInverseGerm (x:ℂ)=(scaledRealInverse x:ℂ) ∧
      0<scaledRealInverse x ∧ scaledRealInverse x<criticalZ ∧ scaledRealInverse x ≤ 2*x := by
  have hW:Tendsto (fun x:ℝ=>(scaledRealInverse x:ℂ)) (𝓝 0) (𝓝 (0:ℂ)):=by
    have hw:=Complex.continuous_ofReal.continuousAt.tendsto.comp
      scaledRealInverse_hasDerivAt_zero.continuousAt.tendsto
    simpa only [Function.comp_def,scaledRealInverse_zero,Complex.ofReal_zero] using hw
  have hleft:=hW.eventually actualInverseGerm_left_inverse
  have hslope:=scaledRealInverse_hasDerivAt_zero.tendsto_slope_zero_right
  simp only [zero_add,scaledRealInverse_zero,sub_zero,smul_eq_mul] at hslope
  have hbound:=hslope.eventually (eventually_lt_nhds (by norm_num : (1:ℝ)<2))
  have hxi:∀ᶠ x:ℝ in 𝓝[>] 0,x<criticalXi:=
    (eventually_lt_nhds criticalXi_pos).filter_mono nhdsWithin_le_nhds
  filter_upwards [hleft.filter_mono nhdsWithin_le_nhds,hbound,hxi,self_mem_nhdsWithin] with x hl hb hx hx0
  have hxpos:0<x:=hx0
  have hr:=scaledRealInverse_root x ⟨hxpos.le,hx⟩
  rw [hr.2] at hl
  refine ⟨hl,scaledRealInverse_pos x ⟨hxpos,hx⟩,hr.1.2,?_⟩
  have hh:scaledRealInverse x/x<2:=by simpa only [div_eq_mul_inv,mul_comm] using hb
  exact ((div_lt_iff₀ hxpos).mp hh).le

end WP.V5.Brownian.BC.CoefficientRoot
