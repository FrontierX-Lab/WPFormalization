import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.CompactKernel
import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.Sampling
import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.ActualCount

/-! The literal complex heat test and ALL positive repetitions of each actual
short core. Unoriented primitive classes use 1/sinh, incorporating both
orientations of the paper's 1/(2*sinh) orbital summand. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped BigOperators MatrixGroups UpperHalfPlane Topology ENNReal
namespace WP.V5.Stage1.OrbitalGaussian
open Set MeasureTheory WP.Task2.CoefficientsWindows
open WP.Geometry.HyperbolicModel WP.External.HyperbolicPacking

/-- Literal long-repetition heat term, with the cutoff on m*ell. -/
def cutoffHeatRepetition (ell : ℝ) (chi : ℝ→ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  let u : ℝ:=((n : ℝ)+1)*ell
  ((ell*(1-chi u) : ℝ) : ℂ)*geodesicHeatKernel z u/(Real.sinh (u/2) : ℂ)

lemma cutoffHeatRepetition_norm_bound (ell B C c : ℝ) (hell : 0<ell) (hB : 2≤B)
    (hC : 0<C) (chi : ℝ→ℝ) (hchi : ∀u : ℝ,0≤chi u ∧ chi u≤1)
    (hone : ∀u : ℝ,0≤u → u≤B → chi u=1) (z : ℂ)
    (hz : ∀u : ℝ,‖geodesicHeatKernel z u‖≤C*Real.exp (-c*u^2)) (n : ℕ) :
    ‖cutoffHeatRepetition ell chi z n‖≤(C/Real.sinh 1)*
      (if B≤((n : ℝ)+1)*ell then ell*Real.exp (-c*(((n : ℝ)+1)*ell)^2) else 0) := by
  let u : ℝ:=((n : ℝ)+1)*ell
  have hu : 0<u := by dsimp [u];positivity
  by_cases hlong : B≤u
  · have hs : 0<Real.sinh (u/2) := Real.sinh_pos_iff.mpr (half_pos hu)
    have hs1 : 0<Real.sinh 1 := Real.sinh_pos_iff.mpr (by norm_num)
    have hmono : Real.sinh 1≤Real.sinh (u/2) := Real.sinh_le_sinh.mpr (by linarith)
    have hcut0 : 0≤ell*(1-chi u) := mul_nonneg hell.le (sub_nonneg.mpr (hchi u).2)
    have hcut1 : ell*(1-chi u)≤ell := by nlinarith [(hchi u).1]
    have hn : ‖cutoffHeatRepetition ell chi z n‖=
        (ell*(1-chi u))*‖geodesicHeatKernel z u‖/Real.sinh (u/2) := by
      change ‖((ell*(1-chi u) : ℝ) : ℂ)*geodesicHeatKernel z u/(Real.sinh (u/2) : ℂ)‖=_
      rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hcut0,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    rw [hn,ite_eq_left hlong]
    have ht : (ell*(1-chi u))*‖geodesicHeatKernel z u‖≤ell*(C*Real.exp (-c*u^2)) :=
      mul_le_mul hcut1 (hz u) (norm_nonneg _) hell.le
    calc
      _ ≤ (ell*(C*Real.exp (-c*u^2)))/Real.sinh (u/2) := div_le_div_of_nonneg_right ht hs.le
      _ ≤ (ell*(C*Real.exp (-c*u^2)))/Real.sinh 1 :=
        div_le_div_of_nonneg_left (by positivity) hs1 hmono
      _ = _ := by dsimp [u];ring
  · have hsmall : u≤B := (lt_of_not_ge hlong).le
    have hzero : cutoffHeatRepetition ell chi z n=0 := by
      simp only [cutoffHeatRepetition,show chi (((n : ℝ)+1)*ell)=1 from hone u hu.le hsmall,
        sub_self,mul_zero,Complex.ofReal_zero,zero_mul,zero_div]
    rw [hzero,norm_zero,ite_eq_right hlong,mul_zero]

/-- Absolute convergence and a tail independent of the primitive's positive
period. Both all repetitions and the actual complex-time heat test are retained. -/
theorem cutoffHeatRepetition_summable_tail (ell B C c : ℝ) (hell : 0<ell)
    (hB : 2≤B) (hC : 0<C) (hc : 0<c) (chi : ℝ→ℝ)
    (hchi : ∀u : ℝ,0≤chi u ∧ chi u≤1)
    (hone : ∀u : ℝ,0≤u → u≤B → chi u=1) (z : ℂ)
    (hz : ∀u : ℝ,‖geodesicHeatKernel z u‖≤C*Real.exp (-c*u^2)) :
    Summable (cutoffHeatRepetition ell chi z) ∧
      ‖∑'n : ℕ,cutoffHeatRepetition ell chi z n‖≤
        (C/Real.sinh 1)*(Real.sqrt (Real.pi/(c/2))/2)*Real.exp (-(c/2)*B^2) := by
  obtain ⟨hs,ht⟩:=gaussian_long_repetitions c ell B hc hell (by linarith)
  have hcoef : 0≤C/Real.sinh 1 := (div_pos hC (Real.sinh_pos_iff.mpr (by norm_num))).le
  have hmajor:=hs.mul_left (C/Real.sinh 1)
  have hbound:=cutoffHeatRepetition_norm_bound ell B C c hell hB hC chi hchi hone z hz
  refine ⟨hmajor.of_norm_bounded hbound,?_⟩
  calc
    _ ≤ ∑'n : ℕ,(C/Real.sinh 1)*
        (if B≤((n : ℝ)+1)*ell then ell*Real.exp (-c*(((n : ℝ)+1)*ell)^2) else 0) :=
      tsum_of_norm_bounded hmajor.hasSum hbound
    _ = (C/Real.sinh 1)*(∑'n : ℕ,
        if B≤((n : ℝ)+1)*ell then ell*Real.exp (-c*(((n : ℝ)+1)*ell)^2) else 0) := tsum_mul_left
    _ ≤ _ := by
      have hh:=mul_le_mul_of_nonneg_left ht hcoef
      convert hh using 1
      ring

end WP.V5.Stage1.OrbitalGaussian
