import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactFormResolventPole
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-! Compact self-adjoint form mass gives a meromorphic family of variational
resolvents. The spectral projection comes from the actual bounded calculus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Filter Set Metric Module.End
open scoped Topology ComplexConjugate CStarAlgebra

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]

local notation "𝒜" => D →L[ℂ] D

private theorem isolated_real_indicator_continuousOn (B : 𝒜) (x : ℝ) {ε : ℝ} (hε : 0<ε)
    (hIso : ∀ y∈spectrum ℝ B, dist y x<ε → y=x) :
    ContinuousOn (fun y : ℝ => if y=x then (1:ℝ) else 0) (spectrum ℝ B) := by
  intro y hy
  by_cases h : y=x
  · subst y
    have hN : ∀ᶠ z in 𝓝[spectrum ℝ B] x, dist z x<ε :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (ball_mem_nhds x hε)
    have hC : (fun y : ℝ => if y=x then (1:ℝ) else 0) =ᶠ[𝓝[spectrum ℝ B] x] (fun _ => 1) := by
      filter_upwards [hN,self_mem_nhdsWithin] with z hZ hz
      simp only [hIso z hz hZ,ite_true]
    exact continuousWithinAt_const.congr_of_eventuallyEq hC (by simp)
  · have hN : ∀ᶠ z in 𝓝[spectrum ℝ B] y, z≠x :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds ((isClosed_singleton (x := x)).isOpen_compl.mem_nhds h)
    have hC : (fun y : ℝ => if y=x then (1:ℝ) else 0) =ᶠ[𝓝[spectrum ℝ B] y] (fun _ => 0) :=
      hN.mono fun z hz => ite_eq_right hz
    exact continuousWithinAt_const.congr_of_eventuallyEq hC (ite_eq_right h)

private theorem exists_unit_shift_with_eigenprojection (B : 𝒜) (hB : IsSelfAdjoint B)
    (x : ℝ) (hx : x≠0) {ε : ℝ} (hε : 0<ε)
    (hIso : ∀ y∈spectrum ℝ B, dist y x<ε → y=x) :
    ∃ P : 𝒜, P*P=P ∧ B*P=(x:ℂ) • P ∧ P*B=(x:ℂ) • P ∧
      IsUnit ((1:𝒜)-(x:ℂ)⁻¹ • B+P) := by
  let f (y : ℝ) := if y=x then (1:ℝ) else 0
  let g (y : ℝ) := 1-x⁻¹*y
  let u (y : ℝ) := g y+f y
  let P := cfc f B
  have hf : ContinuousOn f (spectrum ℝ B) := isolated_real_indicator_continuousOn B x hε hIso
  have hg : ContinuousOn g (spectrum ℝ B) := (continuous_const.sub (continuous_id.const_mul _)).continuousOn
  have hu : ContinuousOn u (spectrum ℝ B) := hg.add hf
  have huNZ (y : ℝ) (hy : y∈spectrum ℝ B) : u y≠0 := by
    by_cases h : y=x
    · subst y
      simp [u,g,f,inv_mul_cancel₀ hx]
    · simp only [u,g,f,h,ite_false,add_zero]
      intro he
      have hE : x⁻¹*y=1 := (sub_eq_zero.mp he).symm
      apply h
      calc
        _ = x*(x⁻¹*y) := by rw [←mul_assoc,mul_inv_cancel₀ hx,one_mul]
        _ = x := by rw [hE,mul_one]
  have hP : P*P=P := by
    rw [←cfc_mul _ _ _ hf hf]
    apply cfc_congr
    intro y _
    by_cases h : y=x <;> simp [f,h]
  have hId : cfc (id : ℝ → ℝ) B = B := cfc_id' ℝ B hB
  have hProdL : B*P = cfc (fun y : ℝ => y*f y) B := by
    calc
      _ = cfc (id : ℝ → ℝ) B*cfc f B := by rw [hId]
      _ = _ := (cfc_mul _ _ _ continuousOn_id hf).symm
  have hProdR : P*B = cfc (fun y : ℝ => f y*y) B := by
    calc
      _ = cfc f B*cfc (id : ℝ → ℝ) B := by rw [hId]
      _ = _ := (cfc_mul _ _ _ hf continuousOn_id).symm
  have hBP : B*P=(x:ℂ) • P := by
    rw [hProdL]
    change cfc (fun y : ℝ => y*f y) B=x • cfc f B
    rw [←cfc_smul _ _ _ hf]
    apply cfc_congr
    intro y _
    by_cases h : y=x <;> simp [f,h]
  have hPB : P*B=(x:ℂ) • P := by
    rw [hProdR,←hBP,hProdL]
    exact cfc_congr fun _ _ => mul_comm _ _
  have hg0 : cfc g B=1-x⁻¹ • B := by
    have hc : ContinuousOn (fun y : ℝ => x⁻¹*y) (spectrum ℝ B) :=
      (continuous_id.const_mul _).continuousOn
    rw [show g=(fun y : ℝ => 1-x⁻¹*y) from rfl,
      cfc_sub _ _ _ continuousOn_const hc,cfc_const_one ℝ B hB,cfc_const_mul_id _ _ hB]
  have hU : cfc u B=(1:𝒜)-(x:ℂ)⁻¹ • B+P := by
    rw [show u=(fun y => g y+f y) from rfl,cfc_add _ _ _ hg hf,hg0]
    change 1-x⁻¹ • B+P=1-((x:ℂ)⁻¹) • B+P
    rw [←Complex.ofReal_inv]
    rfl
  let V := cfc u⁻¹ B
  have hv := hu.inv₀ huNZ
  have hL : cfc u B*V=1 := by
    change cfc u B*cfc u⁻¹ B=1
    rw [←cfc_mul _ _ _ hu hv,←cfc_const_one ℝ B hB]
    exact cfc_congr fun y hy => mul_inv_cancel₀ (huNZ y hy)
  have hR : V*cfc u B=1 := by
    change cfc u⁻¹ B*cfc u B=1
    rw [←cfc_mul _ _ _ hv hu,←cfc_const_one ℝ B hB]
    exact cfc_congr fun y hy => inv_mul_cancel₀ (huNZ y hy)
  exact ⟨P,hP,hBP,hPB,hU ▸ ⟨⟨cfc u B,V,hL,hR⟩,rfl⟩⟩

/-- The inverse of the bounded shift of the original compact form mass
is meromorphic at every complex parameter, including real points of the continuum. -/
theorem compact_selfAdjoint_form_resolvent_meromorphicAt
    (B : 𝒜) (hComp : IsCompactOperator B) (hB : IsSelfAdjoint B) (z : ℂ) :
    MeromorphicAt (fun t : ℂ => Ring.inverse ((1:𝒜)-t • B)) z := by
  let T (t : ℂ) : 𝒜 := 1-t • B
  have hA : AnalyticAt ℂ T z := analyticAt_const.sub (analyticAt_id.smul analyticAt_const)
  by_cases hU : IsUnit (T z)
  · exact (((analyticOnNhd_inverse (𝕜 := ℂ)) (T z) hU).comp (f := T) hA).meromorphicAt
  have hz : z≠0 := by
    intro h
    apply hU
    simp [T,h]
  have hSpec : z⁻¹∈spectrum ℂ B := by
    change ¬ z⁻¹∈resolventSet ℂ B
    intro h
    have hUnit := spectrum.mem_resolventSet_iff.mp h
    have hzU : IsUnit (algebraMap ℂ 𝒜 z) :=
      (isUnit_iff_ne_zero.mpr hz).map (algebraMap ℂ 𝒜)
    have hProd := hzU.mul hUnit
    rw [mul_sub,←map_mul,mul_inv_cancel₀ hz,map_one,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul] at hProd
    exact hU hProd
  have hSymm := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB
  have hEig := (hComp.hasEigenvalue_iff_mem_spectrum (inv_ne_zero hz)).mpr hSpec
  have hConj := hSymm.conj_eigenvalue_eq_self hEig
  have hIm : (z⁻¹).im=0 := by
    have h := congrArg Complex.im hConj
    rw [Complex.conj_im] at h
    linarith
  let x : ℝ := (z⁻¹).re
  have hxE : (x:ℂ)=z⁻¹ := by
    apply Complex.ext <;> simp [x,hIm]
  have hxC : (x:ℂ)≠0 := hxE.symm ▸ inv_ne_zero hz
  have hx : x≠0 := Complex.ofReal_ne_zero.mp hxC
  have hZ : (x:ℂ)⁻¹=z := by rw [hxE,inv_inv]
  obtain ⟨ε,hε,hIso⟩ := compact_selfAdjoint_nonzero_spectrum_isolated B hComp hSymm (x:ℂ) hxC
  have hIsoR (y : ℝ) (hy : y∈spectrum ℝ B) (hD : dist y x<ε) : y=x := by
    have hyC : (y:ℂ)∈spectrum ℂ B := spectrum.algebraMap_mem ℂ hy
    have hDist : dist (y:ℂ) (x:ℂ)=dist y x := Complex.isometry_ofReal.dist_eq _ _
    exact Complex.ofReal_inj.mp (hIso (y:ℂ) hyC (hDist.symm ▸ hD))
  obtain ⟨P,hP,hBP,hPB,hI⟩ := exists_unit_shift_with_eigenprojection B hB x hx hε hIsoR
  rw [←hZ]
  exact compact_form_resolvent_meromorphicAt_of_projection B P (x:ℂ) hxC hP hBP hPB hI

#print axioms compact_selfAdjoint_form_resolvent_meromorphicAt

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
