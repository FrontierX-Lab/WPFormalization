import Mathlib.Probability.Distributions.Cauchy

/-! The actual source residual-pole kernel in its original r coordinate.
Every positive width is allowed, uniformly as it tends to zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped BigOperators NNReal
namespace WP.V5.Stage1.RegularizedVariation
open Real Set MeasureTheory ProbabilityTheory

lemma pole_kernel_eq_cauchy (d : ℝ) (hd : 0<d) (r : ℝ) :
    2*d/(d^2+r^2)=(2*Real.pi)*cauchyPDFReal 0 (NNReal.mk d hd.le) r := by
  have hden : d^2+r^2≠0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (sq_nonneg r)).ne'
  rw [cauchyPDFReal_def]
  simp only [NNReal.coe_mk,sub_zero]
  field_simp [hden,Real.pi_ne_zero]
  ring

lemma pole_kernel_integrable (d : ℝ) (hd : 0<d) :
    Integrable (fun r : ℝ=>2*d/(d^2+r^2)) := by
  simp_rw [pole_kernel_eq_cauchy d hd]
  exact (integrable_cauchyPDFReal (γ:=NNReal.mk d hd.le) 0).const_mul _

/-- Exact 2*pi mass, independent of EVERY d>0, not only d bounded below. -/
theorem pole_kernel_mass (d : ℝ) (hd : 0<d) :
    (∫r : ℝ,2*d/(d^2+r^2))=2*Real.pi := by
  simp_rw [pole_kernel_eq_cauchy d hd]
  rw [integral_const_mul,integral_cauchyPDFReal_eq_one 0 (by
    exact NNReal.coe_ne_zero.mp (by simpa only [NNReal.coe_mk] using hd.ne') : NNReal.mk d hd.le≠0),mul_one]

lemma pole_kernel_nonnegative (d : ℝ) (hd : 0<d) (r : ℝ) : 0≤2*d/(d^2+r^2) := by positivity

/-- The source unshifted heat weight, with a uniform bound through residual
poles approaching the threshold; t=0 is included as a stronger endpoint. -/
theorem heat_weighted_pole_kernel (t d : ℝ) (ht : 0≤t) (hd : 0<d) :
    Integrable (fun r : ℝ=>Real.exp (-t*((1/4 : ℝ)+r^2))*(2*d/(d^2+r^2))) ∧
    (∫r : ℝ,Real.exp (-t*((1/4 : ℝ)+r^2))*(2*d/(d^2+r^2)))≤2*Real.pi := by
  have hkn:=pole_kernel_nonnegative d hd
  have hheat (r : ℝ) : Real.exp (-t*((1/4 : ℝ)+r^2))≤1 :=
    Real.exp_le_one_iff.mpr (by
      have hp : 0≤(1/4 : ℝ)+r^2 := by positivity
      nlinarith [mul_nonneg ht hp])
  have hb (r : ℝ) : Real.exp (-t*((1/4 : ℝ)+r^2))*(2*d/(d^2+r^2))≤2*d/(d^2+r^2) :=
    mul_le_of_le_one_left (hkn r) (hheat r)
  have hk:=pole_kernel_integrable d hd
  have hi : Integrable (fun r : ℝ=>Real.exp (-t*((1/4 : ℝ)+r^2))*(2*d/(d^2+r^2))) := by
    apply hk.mono'
    · have hc : Continuous (fun r : ℝ=>2*d/(d^2+r^2)) :=
        continuous_const.div (by fun_prop) (fun r=>
          (add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (sq_nonneg r)).ne')
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · exact Filter.Eventually.of_forall (fun r=>by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hkn r))]
        exact hb r)
  exact ⟨hi,(integral_mono hi hk hb).trans_eq (pole_kernel_mass d hd)⟩

/-- Any finite actual residual-pole list has the sum of its individual heat
mass bounds. No bound on the number of poles or pole-order dictionary is assumed. -/
theorem finite_heat_weighted_pole_bound (M : ℕ) (d : Fin M→ℝ)
    (hd : ∀j,0<d j) (t : ℝ) (ht : 0≤t) :
    Integrable (fun r : ℝ=>Real.exp (-t*((1/4 : ℝ)+r^2))*
      (∑j : Fin M,2*d j/((d j)^2+r^2))) ∧
    (∫r : ℝ,Real.exp (-t*((1/4 : ℝ)+r^2))*(∑j : Fin M,2*d j/((d j)^2+r^2)))≤
      2*Real.pi*(M : ℝ) := by
  have hi (j : Fin M) := (heat_weighted_pole_kernel t (d j) ht (hd j)).1
  have hsum : Integrable (fun r : ℝ=>∑j : Fin M,
      Real.exp (-t*((1/4 : ℝ)+r^2))*(2*d j/((d j)^2+r^2))) :=
    integrable_finsetSum _ (fun j _=>hi j)
  constructor
  · simpa only [Finset.mul_sum] using hsum
  · simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ (fun j _=>hi j)]
    calc
      _ ≤ ∑_j : Fin M,2*Real.pi := Finset.sum_le_sum
        (fun j _=>(heat_weighted_pole_kernel t (d j) ht (hd j)).2)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring

end WP.V5.Stage1.RegularizedVariation
