import Papers.WP.Proof.Spectral.Huang.CriticalKernel.FixedSeparatingKernelRemainder

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External CoefficientIdentification Filter Finset
open scoped Topology

theorem separating_kernel_coefficient_order_mono {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (n R S j : ℕ) (hRS : R ≤ S) (hj : 1 ≤ j) (hjR : j ≤ R)
    (x : ℝ) (hx : 0 ≤ x) : separatingKernelCoefficient G n R j x=separatingKernelCoefficient G n S j x := by
  have hR := actual_separating_fixed_remainder G n R x hx
  have hS := actual_separating_fixed_remainder G n S x hx
  have hs := finite_prefix_remainder_restrict (fun g => orderedSeparatingTail G g n 0 x)
    (fun g : ℕ => (g : ℝ)) (separatingKernelSeries G n S x) S
    (tendsto_natCast_atTop_atTop (R := ℝ)) hS R hRS
  have hh := fixed_finite_inverse_coefficients_unique (fun g => orderedSeparatingTail G g n 0 x)
    (fun g : ℕ => (g : ℝ)) (separatingKernelSeries G n R x) (separatingKernelSeries G n S x) R
    (tendsto_natCast_atTop_atTop (R := ℝ)) hR hs j hjR
  simpa only [separatingKernelSeries, ite_eq_right (show j≠0 by omega)] using hh

def canonicalSeparatingKernelCoefficient {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (n j : ℕ) (x : ℝ) : ℝ := separatingKernelCoefficient G n j j x

theorem separating_kernel_coefficient_eq_canonical {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (n R j : ℕ) (hj : 1 ≤ j) (hjR : j ≤ R)
    (x : ℝ) (hx : 0 ≤ x) :
    separatingKernelCoefficient G n R j x=canonicalSeparatingKernelCoefficient G n j x :=
  (separating_kernel_coefficient_order_mono G n j R j hjR hj le_rfl x hx).symm

lemma canonical_separating_expansion {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g n R : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (∑ j ∈ Icc 1 R, separatingKernelCoefficient G n R j x/(g : ℝ)^j) =
      ∑ j ∈ Icc 1 R, canonicalSeparatingKernelCoefficient G n j x/(g : ℝ)^j := by
  apply sum_congr rfl
  intro j hj
  rw [separating_kernel_coefficient_eq_canonical G n R j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 x hx]

end WP.V5.Spectral.RetainedProof
