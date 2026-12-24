import Papers.WP.Proof.Statements.V5.DenseGeometry.Parameters
import Papers.WP.Proof.Volumes.FixedGenusNormalization
import Papers.WP.Proof.Coefficients.V5GraphCoefficient.ActualFactors
import Papers.WP.Proof.Analysis.CoefficientScaling
import Papers.WP.Proof.Analysis.StationaryTaylorCoefficients

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace WP.V5.DenseGeometry
open Set Filter
open scoped Topology

/-- The positive-genus cusp allocation sum B_i,j,r(v), in actual volume-model normalization. -/
def tiltedGenusAllocation (P : PsiTheory) (g n i j r : ℕ) (v : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ) *
    volumeModel P i (a + r) * volumeModel P j (n - a + r) /
      volumeModel P g n * Real.exp (v * (a : ℝ))

namespace PositiveGenus
open WP.Analysis WP.V5.Stage1.GraphCoefficient

lemma tilted_product_coefficient (P : PsiTheory) (i j r n : ℕ) (hr : 1 ≤ r) (v : ℝ) :
    realCoeff (fun z => iteratedDeriv r (Phi P i) ((Real.exp v:ℂ)*z) *
      iteratedDeriv r (Phi P j) z) n =
    ∑ a ∈ Finset.range (n+1), realCoeff (iteratedDeriv r (Phi P i)) a *
      realCoeff (iteratedDeriv r (Phi P j)) (n-a) * Real.exp (v*(a:ℝ)) := by
  have hi : AnalyticAt ℂ (iteratedDeriv r (Phi P i)) 0 :=
    marked_generating_analytic_disk P i r 0 (by simpa using WP.Analysis.xCritical_pos_parameter)
  have hj : AnalyticAt ℂ (iteratedDeriv r (Phi P j)) 0 :=
    marked_generating_analytic_disk P j r 0 (by simpa using WP.Analysis.xCritical_pos_parameter)
  have ht := congrArg (PowerSeries.coeff n) (taylor_mul
    (f := fun z : ℂ => iteratedDeriv r (Phi P i) ((Real.exp v:ℂ)*z))
    (g := iteratedDeriv r (Phi P j))
    (hi.comp_of_eq (analyticAt_const.mul analyticAt_id) (by simp)) hj)
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at ht
  simp only [taylor_coeff,coeff_complex_scale_left] at ht
  have hei (a : ℕ) : coeff (iteratedDeriv r (Phi P i)) a =
      (realCoeff (iteratedDeriv r (Phi P i)) a : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using ((marked_positiveJets P i r hr).coefficient_nonneg a).2
  have hej (a : ℕ) : coeff (iteratedDeriv r (Phi P j)) a =
      (realCoeff (iteratedDeriv r (Phi P j)) a : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using ((marked_positiveJets P j r hr).coefficient_nonneg a).2
  have h := congrArg Complex.re ht
  change realCoeff _ n = _ at h
  rw [h]
  rw [←Complex.reCLM_apply,map_sum]
  simp only [Complex.reCLM_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [hei,hej,←Complex.ofReal_pow]
  simp only [←Complex.ofReal_mul,Complex.ofReal_re]
  rw [show v*(a:ℝ)=(a:ℝ)*v by ring,Real.exp_nat_mul]
  ring

lemma allocation_term (P : PsiTheory) (g n i j r a : ℕ)
    (hn : 1 ≤ n) (hi : 1 ≤ i) (hj : 1 ≤ j) (hr : 1 ≤ r)
    (he : i+j+r=g+1) (ha : a ≤ n) (v : ℝ) :
    (n.choose a : ℝ) * volumeModel P i (a+r) * volumeModel P j (n-a+r) /
        volumeModel P g n * Real.exp (v*(a:ℝ)) =
      (n:ℝ)/physicalP^r *
        (realCoeff (iteratedDeriv r (Phi P i)) a *
          realCoeff (iteratedDeriv r (Phi P j)) (n-a) * Real.exp (v*(a:ℝ))) /
        realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) := by
  have hg : 2 ≤ g := by omega
  have hV : volumeModel P g n ≠ 0 :=
    (diagonal_volume_pos_nonempty P g n hn (by unfold Stable;omega)).ne'
  have hP : (2*Real.pi^2:ℝ) ≠ 0 := by positivity
  have hd : dimension g n=dimension i (a+r)+dimension j (n-a+r)+r := by
    unfold dimension
    omega
  have hf : (n.factorial:ℝ)=(n:ℝ)*((n-1).factorial:ℝ) := by
    have h : n=n-1+1 := by omega
    conv_lhs => rw [h,Nat.factorial_succ]
    push_cast
    simp only [Nat.cast_sub hn,Nat.cast_one]
    ring
  rw [WP.FixedGenus.derivative_coefficient_volume P i r a,
    WP.FixedGenus.derivative_coefficient_volume P j r (n-a),
    WP.FixedGenus.derivative_coefficient_volume P g 1 (n-1),Nat.sub_add_cancel hn,
    Nat.cast_choose ℝ ha,hd,pow_add,pow_add,hf]
  delta physicalP
  field_simp [hV,hP]

lemma actual_allocation_coefficient (P : PsiTheory) (g n i j r : ℕ)
    (hn : 1 ≤ n) (hi : 1 ≤ i) (hj : 1 ≤ j) (hr : 1 ≤ r)
    (he : i+j+r=g+1) (v : ℝ) :
    tiltedGenusAllocation P g n i j r v = (n:ℝ)/physicalP^r *
      realCoeff (fun z => iteratedDeriv r (Phi P i) ((Real.exp v:ℂ)*z) *
        iteratedDeriv r (Phi P j) z) n /
      realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) := by
  rw [tiltedGenusAllocation,tilted_product_coefficient P i j r n hr v,
    Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  exact allocation_term P g n i j r a hn hi hj hr he (by
    have hh := Finset.mem_range.mp ha;omega) v

end PositiveGenus
end WP.V5.DenseGeometry
