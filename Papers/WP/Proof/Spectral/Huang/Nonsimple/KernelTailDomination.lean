import Papers.WP.Proof.Spectral.Huang.UniformKernel.UniformKernelError

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup Finset Real

lemma pattern_tail_le_full_boundary_tail {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {k:ℕ}(p:CarrierPattern k)(g n h a R:ℕ)(x:Fin k→ℝ)(hx:∀i,0 ≤ x i) :
    patternBoundaryTail G p g n h a R x ≤ complementaryBoundaryTail G g n h a k R x := by
  unfold complementaryBoundaryTail
  exact single_le_sum (fun p _=>actual_pattern_boundary_tail_nonneg G p g n h a R x hx) (mem_univ p)

/-- The original all-E positive-tail premise is enough for each actual pattern;
all retained costs are supplied by the proved uniform actual-kernel theorem. -/
theorem actual_kernel_error_with_full_tail (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P) :
    ∃C:ℕ,8 ≤ C ∧ ∀{k:ℕ}(p:CarrierPattern k)(g n h a R:ℕ)(T E:ℝ),
      0 ≤ T → ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      3 ≤ 2*h+a+k → carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ →
      2*R<ambientFactorialIndex g n →
      (∀x:Fin k→ℝ,(∀i,0 ≤ x i) → complementaryBoundaryTail G g n h a k R x ≤
        E*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i)) →
      ∀x:Fin k→ℝ,(∀i,0 ≤ x i) →
      |actualCarrierKernel G p g n h a x-
        ∑j∈Icc 1 R,retainedKernelCoefficient G p n h a R j x/(g:ℝ)^j| ≤
      (E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T))*
        (1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i) := by
  obtain ⟨C,hC,hkernel⟩ := actual_kernel_uniform_error P G
  refine ⟨C,hC,?_⟩
  intro k p g n h a R T E hT hdom hst hm hN htail x hx
  have hmain := hkernel p g n h a R T hT hdom hst hm hN x hx
  have hpat := (pattern_tail_le_full_boundary_tail G p g n h a R x hx).trans (htail x hx)
  calc
    _ ≤ patternBoundaryTail G p g n h a R x+
        (n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)*
          (1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i) := hmain
    _ ≤ E*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i)+
        (n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T)*
          (1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i) := add_le_add hpat le_rfl
    _ = _ := by ring

end WP.V5.Spectral.RetainedProof
