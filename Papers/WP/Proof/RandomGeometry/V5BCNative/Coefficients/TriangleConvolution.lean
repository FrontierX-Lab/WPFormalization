import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The exact measure-preserving triangular change of variables for BC (22).
There is no orientation multiplicity: (u,a) maps to (a,u-a) with unit Jacobian. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open MeasureTheory Set

abbrev AnglePair := ℝ×ℝ

def triangleShear : AnglePair ≃ᵐ AnglePair where
  toFun p := (p.2,p.1-p.2)
  invFun p := (p.1+p.2,p.1)
  left_inv p := by
    apply Prod.ext
    · dsimp;ring
    · rfl
  right_inv p := by
    apply Prod.ext
    · rfl
    · dsimp;ring
  measurable_toFun := by
    change Measurable (fun p:AnglePair=>(p.2,p.1-p.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p:AnglePair=>(p.1+p.2,p.1))
    fun_prop

lemma triangleShear_apply (p:AnglePair) : triangleShear p=(p.2,p.1-p.2):=rfl

lemma triangleShear_preserving : MeasurePreserving triangleShear volume volume := by
  change MeasurePreserving (fun p:ℝ×ℝ=>(p.2,p.1-p.2))
    ((volume:Measure ℝ).prod volume) ((volume:Measure ℝ).prod volume)
  exact measurePreserving_prod_sub_swap volume volume

def clippedAngle (f:ℝ→ℂ) : ℝ→ℂ := (Icc (0:ℝ) Real.pi).indicator f

def triangleProduct (θ:ℝ) (f:ℝ→ℂ) (p:AnglePair) : ℂ :=
  if θ<p.1+p.2 ∧ p.1+p.2<Real.pi then clippedAngle f p.1*clippedAngle f p.2 else 0

lemma triangleProduct_integrable (θ:ℝ) (f:ℝ→ℂ) (hf:Continuous f) :
    Integrable (triangleProduct θ f) := by
  have hg:Integrable (clippedAngle f):=(hf.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hset:MeasurableSet {p:AnglePair | θ<p.1+p.2 ∧ p.1+p.2<Real.pi}:=
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)).inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const)
  change Integrable (fun p:AnglePair=>if θ<p.1+p.2 ∧ p.1+p.2<Real.pi then
    clippedAngle f p.1*clippedAngle f p.2 else 0) ((volume:Measure ℝ).prod volume)
  convert (hg.mul_prod hg).indicator hset using 1
  funext p
  by_cases hp:θ<p.1+p.2 ∧ p.1+p.2<Real.pi
  · rw [ite_eq_left hp,Set.indicator_of_mem (s:={p:AnglePair | θ<p.1+p.2 ∧ p.1+p.2<Real.pi}) (a:=p) hp]
  · rw [ite_eq_right hp,Set.indicator_of_notMem (s:={p:AnglePair | θ<p.1+p.2 ∧ p.1+p.2<Real.pi}) (a:=p) hp]

lemma clippedAngle_pair (f:ℝ→ℂ) (u:ℝ) (hu:u ∈ Icc 0 Real.pi) :
    (fun a:ℝ=>clippedAngle f a*clippedAngle f (u-a))=
      (Icc (0:ℝ) u).indicator (fun a:ℝ=>f a*f (u-a)) := by
  classical
  funext a
  by_cases ha:a ∈ Icc 0 u
  · have haπ:a ∈ Icc 0 Real.pi:=⟨ha.1,ha.2.trans hu.2⟩
    have hbπ:u-a ∈ Icc 0 Real.pi:=⟨sub_nonneg.mpr ha.2,by linarith [ha.1,hu.2]⟩
    simp only [clippedAngle,Set.indicator_of_mem haπ,Set.indicator_of_mem hbπ,Set.indicator_of_mem ha]
  · have he:¬ (a ∈ Icc (0:ℝ) Real.pi ∧ u-a ∈ Icc (0:ℝ) Real.pi):=by
      rintro ⟨haπ,hbπ⟩
      exact ha ⟨haπ.1,by linarith [hbπ.1]⟩
    rcases not_and_or.mp he with hA|hB
    · simp only [clippedAngle,Set.indicator_of_notMem hA,zero_mul,Set.indicator_of_notMem ha]
    · simp only [clippedAngle,Set.indicator_of_notMem hB,mul_zero,Set.indicator_of_notMem ha]

lemma triangleProduct_inner (θ:ℝ) (hθ:0 ≤ θ) (f:ℝ→ℂ) (u:ℝ) :
    (∫ a:ℝ,triangleProduct θ f (triangleShear (u,a)))=
      if θ<u ∧ u<Real.pi then ∫ a:ℝ in 0..u,f a*f (u-a) else 0 := by
  classical
  have he:(fun a:ℝ=>triangleProduct θ f (triangleShear (u,a)))=
      fun a:ℝ=>if θ<u ∧ u<Real.pi then clippedAngle f a*clippedAngle f (u-a) else 0 := by
    funext a
    rw [triangleShear_apply]
    dsimp only [triangleProduct]
    rw [show a+(u-a)=u by ring]
  rw [he]
  by_cases hu:θ<u ∧ u<Real.pi
  · simp only [ite_eq_left hu]
    rw [clippedAngle_pair f u ⟨hθ.trans hu.1.le,hu.2.le⟩,integral_indicator measurableSet_Icc,
      integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (hθ.trans hu.1.le)]
  · simp only [ite_eq_right hu,integral_zero]

lemma triangle_convolution_integral (θ:ℝ) (hθ:θ ∈ Icc 0 Real.pi)
    (f:ℝ→ℂ) (hf:Continuous f) :
    (∫ p:AnglePair,triangleProduct θ f p)=
      ∫ u:ℝ in θ..Real.pi,∫ a:ℝ in 0..u,f a*f (u-a) := by
  have hInt:=triangleProduct_integrable θ f hf
  have hPull:=triangleShear_preserving.integrable_comp_of_integrable hInt
  rw [←triangleShear_preserving.integral_comp' (triangleProduct θ f)]
  change Integrable (fun p:AnglePair=>triangleProduct θ f (triangleShear p)) volume at hPull
  rw [Measure.volume_eq_prod] at hPull
  rw [Measure.volume_eq_prod,integral_prod _ hPull]
  simp_rw [triangleProduct_inner θ hθ.1]
  have he:(fun u:ℝ=>if θ<u ∧ u<Real.pi then ∫ a:ℝ in 0..u,f a*f (u-a) else 0)=
      (Ioo θ Real.pi).indicator (fun u:ℝ=>∫ a:ℝ in 0..u,f a*f (u-a)):=by
    funext u
    simp only [Set.indicator,mem_Ioo]
  rw [he,integral_indicator measurableSet_Ioo,←integral_Ioc_eq_integral_Ioo,
    ←intervalIntegral.integral_of_le hθ.2]

end WP.V5.Brownian.BC.CoefficientRoot
