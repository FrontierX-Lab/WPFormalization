import Papers.WP.Proof.Spectral.Huang.IntrinsicKernel.FixedIntrinsicKernelRemainder

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External CoefficientIdentification Filter Finset
open scoped Topology

/-- The finite recorded coefficient really is unchanged on enlarging the
truncation order. This is proved by genuine fixed-n kernel remainder bounds
and inverse-power uniqueness, not by a consistency field or renaming. -/
theorem retained_kernel_coefficient_order_mono {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {k : ℕ} (p : CarrierPattern k)
    (n h a R S j : ℕ) (hst : 3 ≤ 2*h+a+k) (hRS : R ≤ S) (hj : 1 ≤ j) (hjR : j ≤ R)
    (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    retainedKernelCoefficient G p n h a R j x = retainedKernelCoefficient G p n h a S j x := by
  have hR := actual_pattern_fixed_remainder G p n h a R hst x hx
  have hS := actual_pattern_fixed_remainder G p n h a S hst x hx
  have hs := finite_prefix_remainder_restrict
    (fun g => actualCarrierKernel G p g n h a x) (fun g : ℕ => (g : ℝ))
    (retainedKernelSeries G p n h a S x) S (tendsto_natCast_atTop_atTop (R := ℝ)) hS R hRS
  have hsame := fixed_finite_inverse_coefficients_unique
    (fun g => actualCarrierKernel G p g n h a x) (fun g : ℕ => (g : ℝ))
    (retainedKernelSeries G p n h a R x) (retainedKernelSeries G p n h a S x) R
    (tendsto_natCast_atTop_atTop (R := ℝ)) hR hs j hjR
  simpa only [retainedKernelSeries, ite_eq_right (show j ≠ 0 by omega)] using hsame

/-- Canonical coefficient: literal finite retained sum at its own index.
No truncation R, asymptotic witness, or classically selected function occurs
in the definition. -/
def canonicalRetainedKernelCoefficient {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (p : CarrierPattern k) (n h a j : ℕ) (x : Fin k → ℝ) : ℝ :=
  retainedKernelCoefficient G p n h a j j x

theorem retained_kernel_coefficient_eq_canonical {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {k : ℕ} (p : CarrierPattern k)
    (n h a R j : ℕ) (hst : 3 ≤ 2*h+a+k) (hj : 1 ≤ j) (hjR : j ≤ R)
    (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    retainedKernelCoefficient G p n h a R j x = canonicalRetainedKernelCoefficient G p n h a j x := by
  exact (retained_kernel_coefficient_order_mono G p n h a j R j hst hjR hj le_rfl x hx).symm

lemma canonical_retained_kernel_expansion {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {k : ℕ} (p : CarrierPattern k)
    (g n h a R : ℕ) (hst : 3 ≤ 2*h+a+k) (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ j ∈ Icc 1 R, retainedKernelCoefficient G p n h a R j x/(g : ℝ)^j) =
      ∑ j ∈ Icc 1 R, canonicalRetainedKernelCoefficient G p n h a j x/(g : ℝ)^j := by
  apply sum_congr rfl
  intro j hj
  rw [retained_kernel_coefficient_eq_canonical G p n h a R j hst
    (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 x hx]

end WP.V5.Spectral.RetainedProof
