import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.MarkedModelEquation
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.CriticalDictionary
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.BoundedKernelUniqueness

/-! Positivity and a common bounded actual Bessel family on the full closed
angle interval. Native truncation remains zero outside [0,pi). -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open WP WP.Analysis WP.V5.BC Set MeasureTheory

def markedReal (θ y:ℝ) : ℝ := (markedEntire θ (y:ℂ)).re

def angularRealModel (y:ℝ) : ℝ→ℝ :=
  (Ico (0:ℝ) Real.pi).indicator (fun θ:ℝ=>markedReal θ y)

lemma markedEntire_real (θ y:ℝ) : markedEntire θ (y:ℂ)=(markedReal θ y:ℂ) := by
  apply Complex.ext
  · rfl
  · have he:(θ:ℂ)^2*(y:ℂ)=((θ^2*y:ℝ):ℂ):=by push_cast;rfl
    simp only [markedEntire,he,Complex.mul_im,Complex.neg_im,
      Complex.ofReal_im,iteratedDeriv_X_im_ofReal,mul_zero,zero_mul,neg_zero,add_zero]

lemma markedReal_continuous (y:ℝ) : Continuous (fun θ:ℝ=>markedReal θ y) :=
  Complex.continuous_re.comp (markedAngle_continuous (y:ℂ))

lemma markedReal_argument (θ y:ℝ) (hθ:θ ∈ Icc 0 Real.pi) (hy:y ∈ Icc 0 criticalZ) :
    θ^2*y ∈ Icc 0 y₀ := by
  have hs:θ^2 ≤ Real.pi^2:=(sq_le_sq₀ hθ.1 Real.pi_pos.le).mpr hθ.2
  refine ⟨mul_nonneg (sq_nonneg _) hy.1,?_⟩
  calc
    θ^2*y ≤ Real.pi^2*y:=mul_le_mul_of_nonneg_right hs hy.1
    _ ≤ Real.pi^2*criticalZ:=mul_le_mul_of_nonneg_left hy.2 (sq_nonneg _)
    _ = y₀:=by rw [criticalZ];field_simp

lemma markedReal_nonneg (θ y:ℝ) (hθ:θ ∈ Icc 0 Real.pi) (hy:y ∈ Icc 0 criticalZ) :
    0 ≤ markedReal θ y := by
  have harg:=markedReal_argument θ y hθ hy
  have hn:=second_X_neg_interval (θ^2*y) ⟨harg.1,by linarith [harg.2,y₀_lt_three_halves]⟩
  have he:(θ:ℂ)^2*(y:ℂ)=((θ^2*y:ℝ):ℂ):=by push_cast;rfl
  change 0 ≤ (markedEntire θ (y:ℂ)).re
  simp only [markedEntire,he,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hy.1) hn.le

lemma markedEntire_uniform_bound (θ y:ℝ) (hθ:θ ∈ Icc 0 Real.pi) (hy:y ∈ Icc 0 criticalZ) :
    ‖markedEntire θ (y:ℂ)‖ ≤ 2*y := by
  have harg:=markedReal_argument θ y hθ hy
  have hnorm:‖((θ^2*y:ℝ):ℂ)‖ ≤ 3/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg harg.1]
    linarith [harg.2,y₀_lt_three_halves]
  let f:ℂ:=-iteratedDeriv 2 WP.X ((θ^2*y:ℝ):ℂ)
  have hf:‖f‖ ≤ 2 := by
    calc
      ‖f‖ = ‖(f-1)+1‖:=congrArg norm (by ring)
      _ ≤ ‖f-1‖+‖(1:ℂ)‖:=norm_add_le _ _
      _ ≤ 27/28+1:=add_le_add (minusSecond_sub_one_bound _ hnorm) (by rw [norm_one])
      _ ≤ 2:=by norm_num
  have he:markedEntire θ (y:ℂ)=(y:ℂ)*f := by
    unfold markedEntire
    dsimp only [f]
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy.1]
  nlinarith [mul_le_mul_of_nonneg_left hf hy.1]

lemma angularRealModel_measurable (y:ℝ) : Measurable (angularRealModel y) :=
  (markedReal_continuous y).measurable.indicator measurableSet_Ico

lemma angularRealModel_nonneg (y:ℝ) (hy:y ∈ Icc 0 criticalZ) (θ:ℝ) :
    0 ≤ angularRealModel y θ := by
  classical
  by_cases hθ:θ ∈ Ico (0:ℝ) Real.pi
  · rw [angularRealModel,Set.indicator_of_mem hθ]
    exact markedReal_nonneg θ y ⟨hθ.1,hθ.2.le⟩ hy
  · simp only [angularRealModel,Set.indicator_of_notMem hθ,le_refl]

lemma angularRealModel_bound (y:ℝ) (hy:y ∈ Icc 0 criticalZ) (θ:ℝ) :
    |angularRealModel y θ| ≤ 2*y := by
  classical
  by_cases hθ:θ ∈ Ico (0:ℝ) Real.pi
  · rw [angularRealModel,Set.indicator_of_mem hθ,abs_of_nonneg (markedReal_nonneg θ y ⟨hθ.1,hθ.2.le⟩ hy)]
    exact (Complex.re_le_norm _).trans (markedEntire_uniform_bound θ y ⟨hθ.1,hθ.2.le⟩ hy)
  · rw [angularRealModel,Set.indicator_of_notMem hθ,abs_zero]
    nlinarith [hy.1]

lemma angularGermModel_real (y θ:ℝ) : angularGermModel (y:ℂ) θ=(angularRealModel y θ:ℂ) := by
  classical
  by_cases hθ:θ ∈ Ico (0:ℝ) Real.pi
  · rw [angularGermModel,angularRealModel,Set.indicator_of_mem hθ,Set.indicator_of_mem hθ,markedEntire_real]
  · simp only [angularGermModel,angularRealModel,Set.indicator_of_notMem hθ,Complex.ofReal_zero]

lemma angularRealModel_equation (y x θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi)
    (hS:scaledInverseMap (y:ℂ)=(x:ℂ)) :
    angularRealModel y θ=x+∫ p:AnglePair,realKernel (angularRealModel y) θ p := by
  have h:=actual_bessel_tree_equation θ hθ (y:ℂ)
  have he:(fun p:AnglePair=>if θ<p.1+p.2 ∧ p.1+p.2<Real.pi then
      angularGermModel (y:ℂ) p.1*angularGermModel (y:ℂ) p.2 else 0)=
      fun p:AnglePair=>(realKernel (angularRealModel y) θ p:ℂ) := by
    funext p
    rw [angularGermModel_real,angularGermModel_real]
    unfold realKernel
    split_ifs <;> push_cast <;> rfl
  rw [angularGermModel_real,hS,he,integral_complex_ofReal] at h
  exact_mod_cast h

end WP.V5.Brownian.BC.CoefficientRoot
