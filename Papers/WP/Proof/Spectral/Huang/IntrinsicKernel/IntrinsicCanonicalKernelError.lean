import Papers.WP.Proof.Spectral.Huang.IntrinsicKernel.KernelCoefficientConsistency

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup Finset Real

/-- Complete per-pattern carrier kernel approximation with the source's
intrinsic t=R+m+1, length2t and genuinely R-independent canonical coefficients.
The error is the literal positive pattern tail plus the retained error. -/
theorem actual_canonical_kernel_intrinsic_error (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ C : ℕ, 8 ≤ C ∧ ∀ {k : ℕ} (p : CarrierPattern k) (g n h a R : ℕ),
      ((C*intrinsicKernelOrder R h a k : ℕ) : ℝ)^C * (n+1 : ℝ) ≤ g →
      3 ≤ 2*h+a+k → 2*R < ambientFactorialIndex g n →
      ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) →
      |actualCarrierKernel G p g n h a x -
        ∑ j ∈ Icc 1 R, canonicalRetainedKernelCoefficient G p n h a j x/(g : ℝ)^j| ≤
        patternBoundaryTail G p g n h a R x +
          (n+1 : ℝ)^(R+2)/(g : ℝ)^(R+1) *
            ((C*intrinsicKernelOrder R h a k : ℕ) : ℝ)^(C*intrinsicKernelOrder R h a k) *
              (1+∑ i, x i)^(2*intrinsicKernelOrder R h a k) * exp (∑ i, x i) := by
  obtain ⟨C, hC, hkernel⟩ := actual_kernel_intrinsic_error P G
  refine ⟨C, hC, ?_⟩
  intro k p g n h a R hdom hst hN x hx
  rw [← canonical_retained_kernel_expansion G p g n h a R hst x hx]
  exact hkernel p g n h a R hdom hst hN x hx

end WP.V5.Spectral.RetainedProof
