import Papers.WP.Proof.Spectral.Funnel.LongWaist
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.Dictionary

/-! The actual zero-waist group used by the normalized Selberg family.
The integer entries and the diagonal congruence are proved in the
original generators, without replacing their quotient or its graph. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.SchulzeExact

open Set
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelLongWaist
open scoped UpperHalfPlane MatrixGroups NNReal

private def ZeroCongruence (A : SL(2, ℝ)) : Prop :=
  ∃ a b c d : ℤ, A.val = !![1 + 4 * (a : ℝ), 2 * (b : ℝ);
    2 * (c : ℝ), 1 + 4 * (d : ℝ)]

private theorem zero_waist_congruence (A : twoParabolicSLGroup 2) : ZeroCongruence A.val := by
  apply Subgroup.closure_induction (p := fun m _ => ZeroCongruence m) _ _ _ _ A.property
  · intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, 1, 0, 0, by norm_num [parabolicA]⟩
    · exact ⟨0, 0, -1, 0, by norm_num [parabolicB]⟩
  · refine ⟨0, 0, 0, 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x y _ _ hx hy
    rcases hx with ⟨a, b, c, d, hx⟩
    rcases hy with ⟨e, f, g, h, hy⟩
    refine ⟨a + e + 4*a*e + b*g, b + f + 4*a*f + 4*b*h,
      c + g + 4*c*e + 4*d*g, d + h + 4*d*h + c*f, ?_⟩
    rw [Matrix.SpecialLinearGroup.coe_mul,hx,hy]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  · intro x _ hx
    rcases hx with ⟨a,b,c,d,hx⟩
    refine ⟨d,-b,-c,a,?_⟩
    rw [Matrix.SpecialLinearGroup.coe_inv,hx,Matrix.adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private theorem zero_waist_int_entry (g : twoParabolicSLGroup 2) (i j : Fin 2) :
    ∃ m : ℤ, (g.val.val i j : ℝ) = (m : ℝ) := by
  obtain ⟨a,b,c,d,h⟩ := zero_waist_congruence g
  fin_cases i <;> fin_cases j
  · exact ⟨1 + 4*a, by rw [h]; norm_num⟩
  · exact ⟨2*b, by rw [h]; norm_num⟩
  · exact ⟨2*c, by rw [h]; norm_num⟩
  · exact ⟨1 + 4*d, by rw [h]; norm_num⟩

/-- The literal zero-waist subgroup is discrete in the ambient real
matrix group. -/
theorem zero_waist_group_discrete : DiscreteTopology (twoParabolicSLGroup 2) := by
  classical
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro A
  let entry (B : twoParabolicSLGroup 2) (i j : Fin 2) : ℝ := B.val.val i j
  have hSL : Continuous (fun g : SL(2,ℝ) => g.val) := continuous_subtype_val
  have hsub : Continuous (fun g : twoParabolicSLGroup 2 => g.val) := continuous_subtype_val
  have hc (i j : Fin 2) : Continuous (fun B => entry B i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (hSL.comp hsub))
  let U : Set (twoParabolicSLGroup 2) :=
    ⋂ i : Fin 2, ⋂ j : Fin 2, {B | |entry B i j - entry A i j| < 1}
  have hu : IsOpen U :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt ((hc i j).sub continuous_const).abs continuous_const
  convert hu using 1
  ext B
  simp only [mem_singleton_iff, U, mem_iInter, mem_ofPred_eq]
  constructor
  · rintro rfl i j
    simp
  · intro h
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    obtain ⟨m,hm⟩ := zero_waist_int_entry B i j
    obtain ⟨n,hn⟩ := zero_waist_int_entry A i j
    have hmn := h i j
    change |B.val.val i j - A.val.val i j| < 1 at hmn
    rw [hm,hn] at hmn ⊢
    obtain ⟨hl,hr⟩ := abs_lt.mp hmn
    have h₁ : (-1 : ℤ) < m-n := by exact_mod_cast hl
    have h₂ : m-n < (1 : ℤ) := by exact_mod_cast hr
    have : m = n := by omega
    rw [this]

private theorem zero_waist_trace_lower (A : twoParabolicSLGroup 2) :
    2 ≤ |Matrix.trace A.val.val| := by
  obtain ⟨a,_,_,d,h⟩ := zero_waist_congruence A
  have he : Matrix.trace A.val.val = ((2 + 4*(a+d) : ℤ) : ℝ) := by
    rw [h,Matrix.trace_fin_two]
    simp
    ring
  rw [he]
  by_contra! hs
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have h₁ : (-2 : ℤ) < 2 + 4*(a+d) := by exact_mod_cast hl
  have h₂ : 2 + 4*(a+d) < (2 : ℤ) := by exact_mod_cast hr
  omega

/-- The zero-waist lift acts freely on the actual upper half-plane.
In particular its centre does not contribute an ineffective stabilizer. -/
theorem zero_waist_group_free : IsCancelSMul (twoParabolicSLGroup 2) ℍ := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro A z hAz
  let a : ℝ := A.val.val 0 0
  let b : ℝ := A.val.val 0 1
  let c : ℝ := A.val.val 1 0
  let d : ℝ := A.val.val 1 1
  let x : ℝ := (z : ℂ).re
  let y : ℝ := (z : ℂ).im
  have hy : 0 < y := z.im_pos
  have hdet : a*d-b*c = 1 := by
    have h := A.val.property
    rwa [Matrix.det_fin_two] at h
  have hD : (c : ℂ)*(z : ℂ)+(d : ℂ) ≠ 0 := by
    intro h
    have hc : c = 0 := by
      have hi := congrArg Complex.im h
      simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,add_zero,Complex.zero_im] at hi
      exact (mul_eq_zero.mp hi).resolve_right hy.ne'
    rw [hc,Complex.ofReal_zero,zero_mul,zero_add] at h
    have hd : d = 0 := Complex.ofReal_eq_zero.mp h
    simp [hc,hd] at hdet
  change A.val • z = z at hAz
  have hact := congrArg (fun w : ℍ => (w : ℂ)) hAz
  rw [UpperHalfPlane.coe_specialLinearGroup_apply] at hact
  change ((a : ℂ)*(z : ℂ)+(b : ℂ))/((c : ℂ)*(z : ℂ)+(d : ℂ)) = (z : ℂ) at hact
  have he := (div_eq_iff hD).mp hact
  have him : a*y = x*(c*y) + y*(c*x+d) := by
    simpa only [x,y,Complex.add_im,Complex.mul_im,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,add_zero,sub_zero] using
        congrArg Complex.im he
  have hre : a*x+b = x*(c*x+d) - y*(c*y) := by
    simpa only [x,y,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,add_zero,sub_zero] using
        congrArg Complex.re he
  have ha : a = d + 2*c*x := by
    have h : (a-d-2*c*x)*y = 0 := by linear_combination him
    exact sub_eq_zero.mp (by
      have hp := (mul_eq_zero.mp h).resolve_right hy.ne'
      linarith only [hp])
  have habs : 2 ≤ |a+d| := by
    have h := zero_waist_trace_lower A
    simpa only [a,d,Matrix.trace_fin_two] using h
  have hc : c = 0 := by
    by_contra h
    have hp : 0 < (c*y)^2 := sq_pos_of_ne_zero (mul_ne_zero h hy.ne')
    have hsq : (a+d)^2 + 4*(c*y)^2 = 4 := by
      rw [ha] at hdet hre ⊢
      linear_combination 4*hdet + 4*c*hre
    have hlt : |a+d| < 2 := by
      rw [← sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2),sq_abs]
      nlinarith only [hsq,hp]
    exact (not_lt_of_ge habs) hlt
  have had : a = d := by simpa only [hc,mul_zero,zero_mul,add_zero] using ha
  have hb : b = 0 := by simp only [had,hc,zero_mul] at hre; linarith
  have hdSq : d^2 = 1 := by rw [had,hc, mul_zero,sub_zero] at hdet; nlinarith
  have hd : d = 1 := by
    rcases sq_eq_one_iff.mp hdSq with h | h
    · exact h
    · obtain ⟨_,_,_,k,hk⟩ := zero_waist_congruence A
      have h' : d = 1+4*(k : ℝ) := by simp [d,hk]
      rw [h] at h'
      have h'' : (-1 : ℤ) = 1 + 4*k := by exact_mod_cast h'
      omega
  apply Subtype.ext
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · change a = 1
    exact had.trans hd
  · change b = 0
    exact hb
  · change c = 0
    exact hc
  · change d = 1
    exact hd

theorem zero_sourceGroup_eq : sourceGroup 0 = twoParabolicSLGroup 2 := by
  simp [sourceGroup]

/-- The actual Schulze source has its normal certificates on the same
quotient at every nonnegative waist, including the pinching endpoint. -/
theorem literalNormalSourceFamily : NormalSourceFamily where
  discrete s := by
    by_cases hs : 0 < s.val
    · exact literalFunnelFamily.discrete ⟨s.val,hs⟩
    · have h : s = 0 := Subtype.ext (le_antisymm (le_of_not_gt hs) s.property)
      rw [h,zero_sourceGroup_eq]
      exact zero_waist_group_discrete
  free s := by
    by_cases hs : 0 < s.val
    · exact literalFunnelFamily.free ⟨s.val,hs⟩
    · have h : s = 0 := Subtype.ext (le_antisymm (le_of_not_gt hs) s.property)
      rw [h,zero_sourceGroup_eq]
      exact zero_waist_group_free
  graph s := by
    by_cases hs : 0 < s.val
    · exact literalFunnelFamily.graph ⟨s.val,hs⟩
    · have h : s = 0 := Subtype.ext (le_antisymm (le_of_not_gt hs) s.property)
      subst s
      let _ : DiscreteTopology (sourceGroup 0) := by
        rw [zero_sourceGroup_eq]
        exact zero_waist_group_discrete
      let _ : IsCancelSMul (sourceGroup 0) ℍ := by
        rw [zero_sourceGroup_eq]
        exact zero_waist_group_free
      exact ActualOperator.closedDifferentialGraph_singleValued _

end WP.V5.Spectral.SchulzeExact
