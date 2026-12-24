import Papers.WP.Proof.Spectral.Huang.Nonsimple.CarrierPatternExpansion
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalBorderedRetained.CarrierKernelErrorIntegral
import Papers.WP.Proof.Spectral.Huang.MeanSource.NormalBorderedRetained.RetainedCoefficientIntegrability

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.NormalBorderedRetained
open WP WP.External WP.V5.Spectral.RetainedProof Set MeasureTheory Finset Real Filter
open WP.V5.Spectral.RawFollowup
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open scoped _root_.Topology


lemma actual_pattern_integral_identity {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (g n h a k R:ℕ)(hs:Stable h (a+k))(p:CarrierPattern k)(f:ℝ→ℝ)(T B:ℝ)
    (hk:1 ≤ k)(hf:HuangTest f T B)
    (herr:Integrable (fun y=>edgeFibre A h a k hs p f T y*
      carrierKernelError G p g n h a R (p.slotLengths y)) volume) :
    Integrable (fun y=>edgeFibre A h a k hs p f T y*actualCarrierKernel G p g n h a (p.slotLengths y)) volume ∧
    (∫y,edgeFibre A h a k hs p f T y*carrierKernelError G p g n h a R (p.slotLengths y)) =
      (∫y in {y:p.Edge→ℝ | ∀e,0<y e},
        edgeFibre A h a k hs p f T y*actualCarrierKernel G p g n h a (p.slotLengths y))-
      ∑j∈Icc 1 R,actualPatternCoefficient G A h a k hs p n R j f T/(g:ℝ)^j := by
  have hcoef (j:ℕ) : Integrable (fun y=>edgeFibre A h a k hs p f T y*
      retainedKernelCoefficient G p n h a R j (p.slotLengths y)/(g:ℝ)^j) volume :=
    (actual_retained_coefficient_integrable G H A Bsrc Wsrc Dsrc h a k hs p n R j f T B hk hf).div_const _
  have hprefix : Integrable (fun y=>∑j∈Icc 1 R,edgeFibre A h a k hs p f T y*
      retainedKernelCoefficient G p n h a R j (p.slotLengths y)/(g:ℝ)^j) volume :=
    integrable_finsetSum _ (fun j _=>hcoef j)
  have hpoint : (fun y=>edgeFibre A h a k hs p f T y*actualCarrierKernel G p g n h a (p.slotLengths y))=
      (fun y=>edgeFibre A h a k hs p f T y*carrierKernelError G p g n h a R (p.slotLengths y)+
        ∑j∈Icc 1 R,edgeFibre A h a k hs p f T y*
          retainedKernelCoefficient G p n h a R j (p.slotLengths y)/(g:ℝ)^j) := by
    funext y
    unfold carrierKernelError
    rw [mul_sub,mul_sum]
    have he : (∑j∈Icc 1 R,edgeFibre A h a k hs p f T y*
        (retainedKernelCoefficient G p n h a R j (p.slotLengths y)/(g:ℝ)^j))=
        ∑j∈Icc 1 R,edgeFibre A h a k hs p f T y*
          retainedKernelCoefficient G p n h a R j (p.slotLengths y)/(g:ℝ)^j := by
      apply sum_congr rfl
      intro j hj
      ring
    rw [he]
    ring
  have hactual : Integrable (fun y=>edgeFibre A h a k hs p f T y*
      actualCarrierKernel G p g n h a (p.slotLengths y)) volume := by
    rw [hpoint]
    exact herr.add hprefix
  refine ⟨hactual,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy=>by
    rw [edge_fibre_zero_nonpositive A h a k hs p f T y hy,zero_mul])]
  have hprefixIntegral : (∫y,∑j∈Icc 1 R,edgeFibre A h a k hs p f T y*
      retainedKernelCoefficient G p n h a R j (p.slotLengths y)/(g:ℝ)^j)=
      ∑j∈Icc 1 R,actualPatternCoefficient G A h a k hs p n R j f T/(g:ℝ)^j := by
    rw [integral_finsetSum _ (fun j _=>hcoef j)]
    apply sum_congr rfl
    intro j hj
    exact integral_div _ _
  have hInt := integral_add herr hprefix
  rw [←hpoint,hprefixIntegral] at hInt
  linarith

/-- Genuine actual single-pattern expansion with genus-independent finite
coefficient integrals and the source all-E tail premise. -/
theorem actual_carrier_pattern_expansion {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)(A:HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered) :
    ∃K:ℝ,1 ≤ K ∧ ∃C:ℕ,8 ≤ C ∧
      ∀(g n h a k R:ℕ)(hs:Stable h (a+k))(p:CarrierPattern k)(f:ℝ→ℝ)(T B E:ℝ),
      1 ≤ k → HuangTest f T B → ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ → 2*R<ambientFactorialIndex g n → 0 ≤ E →
      (∀x:Fin k→ℝ,(∀i,0 ≤ x i) → complementaryBoundaryTail G g n h a k R x ≤
        E*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i)) →
      |(∫y in {y:p.Edge→ℝ | ∀e,0<y e},
          edgeFibre A h a k hs p f T y*actualCarrierKernel G p g n h a (p.slotLengths y))-
        ∑j∈Icc 1 R,actualPatternCoefficient G A h a k hs p n R j f T/(g:ℝ)^j| ≤
        K*(carrierComplexity h a k:ℝ)*(1+T)*exp T*B*
          ((E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T))*
            (1+2*T)^(2*huangOrder R T)*exp (2*T))*(2*T)^(Fintype.card p.Edge) := by
  obtain ⟨K,hK,C,hC,hmain⟩ := actual_carrier_kernel_error_integral G H A Bsrc Wsrc Dsrc
  refine ⟨K,hK,C,hC,?_⟩
  intro g n h a k R hs p f T B E hk hf hdom hm hN hE htail
  obtain ⟨hi,hbound⟩ := hmain g n h a k R hs p f T B E hk hf hdom hm hN hE htail
  rw [←(actual_pattern_integral_identity G H A Bsrc Wsrc Dsrc g n h a k R hs p f T B hk hf hi).2]
  exact hbound

end WP.V5.Spectral.NormalBorderedRetained
