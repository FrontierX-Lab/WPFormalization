import Papers.WP.Proof.Local.ConformalWitness.CuspPuncturedDisk.Exponential
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.RingTheory.Complex

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CuspEuclideanArea
open Set MeasureTheory
open scoped _root_.Topology

/-- The original holomorphic period-one cusp coordinate, with positive
physical angular direction. The source variable is theta+i*u. -/
def expDisk (z:ℂ):ℂ:=Function.Periodic.qParam 1 z

/-- Its actual real derivative is complex multiplication. -/
def expDiskDerivative (z:ℂ):ℂ→L[ℝ]ℂ:=
  (ContinuousLinearMap.toSpanSingleton ℂ
    ((2*(Real.pi:ℂ)*Complex.I)*expDisk z)).restrictScalars ℝ

lemma expDisk_hasDerivAt (z:ℂ):
    HasDerivAt expDisk ((2*(Real.pi:ℂ)*Complex.I)*expDisk z) z:=by
  have h:HasDerivAt (fun w:ℂ=>Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*w))
      (Complex.exp ((2*(Real.pi:ℂ)*Complex.I)*z)*(2*(Real.pi:ℂ)*Complex.I)) z:=
    (Complex.hasDerivAt_exp _).comp z (by
      simpa only [mul_one,id_eq] using (hasDerivAt_id z).const_mul (2*(Real.pi:ℂ)*Complex.I))
  unfold expDisk Function.Periodic.qParam
  simp only [Complex.ofReal_one,div_one]
  convert h using 1
  ring

lemma expDisk_hasFDerivAt (z:ℂ):
    HasFDerivAt expDisk (expDiskDerivative z) z:=
  (expDisk_hasDerivAt z).hasFDerivAt.restrictScalars ℝ

lemma expDisk_norm (z:ℂ):‖expDisk z‖=Real.exp (-2*Real.pi*z.im):=by
  simp only [expDisk,Function.Periodic.norm_qParam,div_one]

lemma expDisk_ne_zero (z:ℂ):expDisk z≠0:=Function.Periodic.qParam_ne_zero z

/-- Positive real Jacobian, including the complete physical 2*pi factor. -/
lemma expDiskDerivative_det (z:ℂ):
    (expDiskDerivative z).det=(2*Real.pi)^2*‖expDisk z‖^2:=by
  simp [expDiskDerivative,ContinuousLinearMap.det,LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq,Complex.normSq_eq_norm_sq]
  ring

/-- The actual half-open fundamental strip is injective. No integer
translate or negative translate is dropped from the fibre argument. -/
lemma expDisk_injOn_strip:
    InjOn expDisk {z:ℂ|z.re∈Ico (0:ℝ) 1}:=by
  intro z hz w hw he
  obtain ⟨m,hm⟩:=
    (WP.V5.Local.ConformalWitness.CuspPuncturedDisk.qParam_eq_iff_int_period
      1 one_ne_zero z w).mp he
  have hre:w.re=z.re+(m:ℝ):=by
    have hh:=congrArg Complex.re hm
    simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.intCast_re,Complex.intCast_im,Complex.ofReal_im,mul_one,mul_zero,sub_zero] using hh
  have hmlo: (-1:ℝ)<(m:ℝ):=by linarith [hz.1,hz.2,hw.1,hw.2]
  have hmhi: (m:ℝ)<1:=by linarith [hz.1,hz.2,hw.1,hw.2]
  have hm0:m=0:=by
    norm_cast at hmlo hmhi
    omega
  simpa only [hm0,Int.cast_zero,zero_mul,add_zero] using hm.symm

end WP.V5.Spectral.CuspEuclideanArea
