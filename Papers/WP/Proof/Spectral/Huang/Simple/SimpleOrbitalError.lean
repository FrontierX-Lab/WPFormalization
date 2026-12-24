import Papers.WP.Proof.Spectral.Huang.Simple.SimpleCoefficientIntegrability
import Papers.WP.Proof.Spectral.Huang.Simple.RepetitionPrefixAlgebra

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External RawFollowup Finset MeasureTheory Set Real

/-- Literal repetition integral of the actual finite simple coefficient. -/
def actualSimpleCoefficient {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (n R j:ℕ)(f:ℝ→ℝ) : ℝ := repetitionIntegral f (simpleVolumeCoefficient G n R j)

def simpleKernelError {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (g n R:ℕ)(x:ℝ) : ℝ := simpleVolumeKernel G g n x-simpleLeadingKernel x-
      ∑j∈Icc 1 R,simpleVolumeCoefficient G n R j x/(g:ℝ)^j

lemma simple_kernel_error_measurable {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (g n R:ℕ)(hg:3 ≤ g) : Measurable (fun x:ℝ=>simpleKernelError G g n R (max 0 x)) := by
  have hleading:Measurable (fun x:ℝ=>simpleLeadingKernel (max 0 x)):=
    simple_leading_kernel_measurable.comp (measurable_const.max measurable_id)
  have hprefix:Measurable (fun x:ℝ=>∑j∈Icc 1 R,simpleVolumeCoefficient G n R j (max 0 x)/(g:ℝ)^j):=
    Finset.measurable_fun_sum _ (fun j _=>(simple_coefficient_measurable G n R j).div_const _)
  exact ((simple_volume_kernel_measurable G g n hg).sub hleading).sub hprefix

/-- Actual full simple-curve repetition integral expansion. Integrability of
all signed coefficient terms and of the actual remainder has been established
before the finite sum is interchanged with the repetition integral. -/
theorem actual_simple_orbital_error (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P) :
    ∃C:ℕ,8 ≤ C ∧ ∀(g n R:ℕ)(f:ℝ→ℝ)(T B E:ℝ),
      3 ≤ g → HuangTest f T B → 0 ≤ E →
      ((C*(R+1):ℕ):ℝ)^C*(n+1:ℝ) ≤ g → 2*R<ambientFactorialIndex g n →
      (∀y:ℝ,0 ≤ y → orderedSeparatingTail G g n (R+1) y ≤ E*exp y) →
      |huangSimpleIntegral G g n f-huangLeadingOrbital f-
        ∑j∈Icc 1 R,actualSimpleCoefficient G n R j f/(g:ℝ)^j| ≤
        (E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*(R+1):ℕ):ℝ)^(C*(R+1)))*
          (1+T)^(2*R+4)*exp T*B := by
  obtain ⟨C,hC,hkernel⟩:=actual_simple_kernel_allE P G
  refine ⟨C,hC,?_⟩
  intro g n R f T B E hg hf hE hdom hN htail
  let M:ℝ:=E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*(R+1):ℕ):ℝ)^(C*(R+1))
  have hM:0 ≤ M:=by dsimp [M];positivity
  have hbound:∀x:ℝ,0<x → |simpleKernelError G g n R x| ≤ M*(1+x)^(2*R+2)*exp x:=
    fun x hx=>hkernel g n R x E hx.le hE hdom hN htail
  obtain ⟨herror,hestimate⟩:=repetition_integrability_of_physical f T B hf (simpleKernelError G g n R)
    (simple_kernel_error_measurable G g n R hg) M (2*R+2) hM hbound
  have hlead:=actual_leading_repetition_integrable f T B hf
  have hcoeff:∀j∈Finset.Icc 1 R,IntegrableOn (repetitionSeries f (simpleVolumeCoefficient G n R j)) (Ioi 0) volume:=
    fun j hj=>actual_simple_coefficient_integrable P G n R j (Finset.mem_Icc.mp hj).1 f T B hf
  have hi:=repetition_prefix_integral_identity f T hf.2.2.2.2.2
    (simpleVolumeKernel G g n) simpleLeadingKernel (simpleVolumeCoefficient G n R) (Icc 1 R) (g:ℝ)
    hlead hcoeff herror
  unfold simpleKernelError at hestimate
  rw [hi.2,actual_leading_repetition_eq] at hestimate
  exact hestimate

end WP.V5.Spectral.RetainedProof
