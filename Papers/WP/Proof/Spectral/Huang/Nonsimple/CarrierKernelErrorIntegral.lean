import Papers.WP.Proof.Spectral.Huang.Nonsimple.ClampedEdgeLengths
import Papers.WP.Proof.Spectral.Huang.Nonsimple.FibreIntegrable
import Papers.WP.Proof.Spectral.Huang.Nonsimple.KernelTailDomination

noncomputable section
universe u v w
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup MeasureTheory Finset Real

/-- Literal difference between the actual kernel and its genuine finite
retained-record prefix. -/
def carrierKernelError {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P){k:ℕ}
    (p:CarrierPattern k)(g n h a R:ℕ)(x:Fin k→ℝ) : ℝ :=
  actualCarrierKernel G p g n h a x-
    ∑j∈Icc 1 R,retainedKernelCoefficient G p n h a R j x/(g:ℝ)^j

lemma clamped_kernel_error_measurable {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P){k:ℕ}
    (p:CarrierPattern k)(g n h a R:ℕ)(hs:Stable h (a+k)) :
    Measurable (fun y=>carrierKernelError G p g n h a R (clampedSlots p y)) := by
  have hvol := actual_carrier_kernel_comp_measurable G p (clampedSlots p)
    (clampedSlots_continuous p).measurable (clampedSlots_nonneg p) g n h a hs
  have hcoeff : Measurable (fun y=>∑j∈Icc 1 R,
      retainedKernelCoefficient G p n h a R j (clampedSlots p y)/(g:ℝ)^j) :=
    Finset.measurable_fun_sum _ (fun j _=>(retained_kernel_coefficient_comp_measurable G p
      (clampedSlots p) (clampedSlots_continuous p).measurable (clampedSlots_nonneg p)
      n h a R j hs).div_const _)
  exact hvol.sub hcoeff

theorem actual_carrier_kernel_error_integral_with_weight {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H)
    (F : (ℝ → ℝ) → ℝ → ℝ) (hw : WeightedEdgeControl A F) :
    ∃K:ℝ,1 ≤ K ∧ ∃C:ℕ,8 ≤ C ∧
      ∀(g n h a k R:ℕ)(hs:Stable h (a+k))(p:CarrierPattern k)(f:ℝ→ℝ)(T B E:ℝ),
      1 ≤ k → HuangTest f T B →
      ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ → 2*R<ambientFactorialIndex g n → 0 ≤ E →
      (∀x:Fin k→ℝ,(∀i,0 ≤ x i) → complementaryBoundaryTail G g n h a k R x ≤
        E*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i)) →
      Integrable (fun y=>edgeFibre A h a k hs p (F f) T y*
        carrierKernelError G p g n h a R (p.slotLengths y)) volume ∧
      |∫y,edgeFibre A h a k hs p (F f) T y*carrierKernelError G p g n h a R (p.slotLengths y)| ≤
        K*(carrierComplexity h a k:ℝ)*(1+T)*exp T*B*
          ((E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T))*
            (1+2*T)^(2*huangOrder R T)*exp (2*T))*
          (2*T)^(Fintype.card p.Edge) := by
  obtain ⟨K,hK,hweighted⟩ := hw
  obtain ⟨C,hC,hkernel⟩ := actual_kernel_error_with_full_tail P G
  refine ⟨K,hK,C,hC,?_⟩
  intro g n h a k R hs p f T B E hk hf hdom hm hN hE htail
  let ρ := huangOrder R T
  let Q:ℝ := E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*ρ:ℕ):ℝ)^(C*ρ)
  let M:ℝ := Q*(1+2*T)^(2*ρ)*exp (2*T)
  have hT := hf.1
  have hQ : 0 ≤ Q := by dsimp [Q];positivity
  have hM : 0 ≤ M := by dsimp [M];positivity
  have hst : 3 ≤ 2*h+a+k := by unfold Stable at hs;omega
  have hbound : ∀y,y∈edgeSupport p T →
      |carrierKernelError G p g n h a R (clampedSlots p y)| ≤ M := by
    intro y hy
    rw [clampedSlots_eq p y hy.1]
    have hx : ∀i,0 ≤ p.slotLengths y i := fun i=>(p.slotLengths_positive y hy.1 i).le
    have hΛ : 0 ≤ ∑i,p.slotLengths y i := sum_nonneg (fun i _=>hx i)
    have hmain := hkernel p g n h a R T E hT hdom hst hm hN htail (p.slotLengths y) hx
    have hpower : (1+∑i,p.slotLengths y i)^(2*ρ) ≤ (1+2*T)^(2*ρ) :=
      pow_le_pow_left₀ (by linarith) (by linarith [hy.2]) _
    have he : exp (∑i,p.slotLengths y i) ≤ exp (2*T) := exp_le_exp.mpr hy.2
    apply hmain.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hpower hQ) he (exp_pos _).le
      (mul_nonneg hQ (by positivity))
  have hh := hweighted h a k hs hk p f T B M hf hM
    (fun y=>carrierKernelError G p g n h a R (clampedSlots p y))
    (clamped_kernel_error_measurable G p g n h a R hs) hbound
  rw [fibre_weight_clamp A h a k hs p (F f) T (carrierKernelError G p g n h a R)]
  exact hh

/-- Actual retained kernel errors can be integrated against the same intrinsic
fibre on the source weaker linear genus domain, using precisely the original
all-E carrier-tail premise. The edge count, support powers and exponential
cost are explicit, before the final uniform scalar absorption. -/
theorem actual_carrier_kernel_error_integral {P:PsiTheory}
    (G:WeilPeterssonGeometry.{u,v} P)(H:HyperbolicCurveGeometry.{u,v,w} G)
    (A:HuangCarrierGeometry G H) :
    ∃K:ℝ,1 ≤ K ∧ ∃C:ℕ,8 ≤ C ∧
      ∀(g n h a k R:ℕ)(hs:Stable h (a+k))(p:CarrierPattern k)(f:ℝ→ℝ)(T B E:ℝ),
      1 ≤ k → HuangTest f T B →
      ((C*huangOrder R T:ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      carrierComplexity h a k ≤ ⌊2*T/Real.pi⌋₊ → 2*R<ambientFactorialIndex g n → 0 ≤ E →
      (∀x:Fin k→ℝ,(∀i,0 ≤ x i) → complementaryBoundaryTail G g n h a k R x ≤
        E*(1+∑i,x i)^(2*huangOrder R T)*exp (∑i,x i)) →
      Integrable (fun y=>edgeFibre A h a k hs p f T y*
        carrierKernelError G p g n h a R (p.slotLengths y)) volume ∧
      |∫y,edgeFibre A h a k hs p f T y*carrierKernelError G p g n h a R (p.slotLengths y)| ≤
        K*(carrierComplexity h a k:ℝ)*(1+T)*exp T*B*
          ((E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*huangOrder R T:ℕ):ℝ)^(C*huangOrder R T))*
            (1+2*T)^(2*huangOrder R T)*exp (2*T))*
          (2*T)^(Fintype.card p.Edge) := by
  exact actual_carrier_kernel_error_integral_with_weight G H A id
    (actual_weighted_fibre_integrable A)

end WP.V5.Spectral.RetainedProof
