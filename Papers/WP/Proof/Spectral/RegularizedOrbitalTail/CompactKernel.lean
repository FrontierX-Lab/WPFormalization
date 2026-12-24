import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.Kernel

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Topology
namespace WP.V5.Stage1.OrbitalGaussian
open WP.Task2.CoefficientsWindows Set

lemma reciprocal_time_re_pos (z : ℂ) (hz : 0<z.re) : 0<(1/(4*z)).re := by
  have hzne : z≠0 := by intro h;simp only [h,Complex.zero_re,lt_self_iff_false] at hz
  have hfour : (4 : ℂ)*z≠0 := mul_ne_zero (by norm_num) hzne
  rw [one_div,Complex.inv_re]
  apply div_pos
  · norm_num [Complex.mul_re]
    positivity
  · exact Complex.normSq_pos.mpr hfour

/-- The ACTUAL unshifted kernel, on ANY compact subset of Re z>0,
with constants before all complex times and all real repetition lengths. -/
theorem geodesicHeatKernel_uniform_gaussian (K : Set ℂ) (hK : IsCompact K)
    (hKre : ∀z∈K,0<z.re) :
    ∃C c : ℝ,0<C ∧ 0<c ∧ ∀z∈K,∀u : ℝ,
      ‖geodesicHeatKernel z u‖≤C*Real.exp (-c*u^2) := by
  by_cases hne : K.Nonempty
  · have hzne (z : ℂ) (hz : z∈K) : z≠0 := by
      intro h
      have hpos := hKre z hz
      simp only [h,Complex.zero_re,lt_self_iff_false] at hpos
    have hfour (z : ℂ) (hz : z∈K) : (4 : ℂ)*z≠0 := mul_ne_zero (by norm_num) (hzne z hz)
    have hcC : ContinuousOn (fun z : ℂ=>(1 : ℂ)/(4*z)) K :=
      continuousOn_const.div (continuousOn_const.mul continuousOn_id) hfour
    have hc : ContinuousOn (fun z : ℂ=>(1/(4*z)).re) K :=
      Complex.continuous_re.comp_continuousOn hcC
    obtain ⟨z0,hz0,hmin⟩:=hK.exists_isMinOn hne hc
    let c : ℝ := (1/(4*z0)).re
    have hcpos : 0<c := reciprocal_time_re_pos z0 (hKre z0 hz0)
    have hdenpos (z : ℂ) (hz : z∈K) : 0<Real.sqrt (4*Real.pi*‖z‖) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) (norm_pos_iff.mpr (hzne z hz)))
    have ha : ContinuousOn (fun z : ℂ=>(1 : ℝ)/Real.sqrt (4*Real.pi*‖z‖)) K :=
      continuousOn_const.div (by fun_prop) (fun z hz=>(hdenpos z hz).ne')
    obtain ⟨A,hA⟩:=hK.exists_bound_of_continuousOn ha
    refine ⟨max 1 A,c,zero_lt_one.trans_le (le_max_left _ _),hcpos,?_⟩
    intro z hz u
    have hamp : (1 : ℝ)/Real.sqrt (4*Real.pi*‖z‖)≤ max 1 A := by
      have hh:=hA z hz
      rw [Real.norm_eq_abs] at hh
      exact (le_abs_self _).trans (hh.trans (le_max_right _ _))
    have hcoef : c≤(1/(4*z)).re := hmin hz
    have hexp : -z.re/4-u^2*(1/(4*z)).re≤ -c*u^2 := by
      have hm:=mul_le_mul_of_nonneg_left hcoef (sq_nonneg u)
      have hzpos:=hKre z hz
      nlinarith
    calc
      ‖geodesicHeatKernel z u‖=(1/Real.sqrt (4*Real.pi*‖z‖))*
          Real.exp (-z.re/4-u^2*(1/(4*z)).re) := by rw [geodesicHeatKernel_norm];ring
      _ ≤ _ := mul_le_mul hamp (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le
        (zero_lt_one.trans_le (le_max_left _ _)).le
  · refine ⟨1,1,by norm_num,by norm_num,?_⟩
    intro z hz _
    exact (hne ⟨z,hz⟩).elim

end WP.V5.Stage1.OrbitalGaussian
