import Papers.WP.Proof.Spectral.Huang.SeparatingKernel.EndpointCostSum
import Papers.WP.Proof.Spectral.Huang.UniformKernel.UniformKernelOrders

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External RawFollowup Finset Real

lemma actual_separating_tail_nonneg {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (g n r:ℕ)(x:ℝ) : 0 ≤ orderedSeparatingTail G g n r x := by
  unfold orderedSeparatingTail
  apply sum_nonneg
  intro q hq
  split_ifs
  · unfold separatingWeight cuspVolume wpVolume
    positivity
  · exact le_rfl

/-- Full actual separating-kernel expansion, with both ordered placements and
all genuine local errors summed. The positive tail remains literal. -/
theorem actual_separating_kernel_uniform (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P) :
    ∃C:ℕ,8 ≤ C ∧ ∀(g n R:ℕ)(x:ℝ),0 ≤ x →
      ((C*(R+1):ℕ):ℝ)^C*(n+1:ℝ) ≤ g → 2*R<ambientFactorialIndex g n →
      |orderedSeparatingTail G g n 0 x-
        ∑j∈Icc 1 R,separatingKernelCoefficient G n R j x/(g:ℝ)^j| ≤
        orderedSeparatingTail G g n (R+1) x+
          (n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*(R+1):ℕ):ℝ)^(C*(R+1))*(1+x)^(2*R+2)*exp x := by
  obtain ⟨B,c,C₀,hB,hc,hC₀,herror⟩:=actual_endpoint_error P G
  obtain ⟨D,hD,hcost⟩:=actual_endpoint_cost_sum B c hB hc
  let C:=max C₀ (D+4)
  have hC:8 ≤ C:=hC₀.trans (le_max_left _ _)
  have hC₀C:C₀ ≤ C:=le_max_left _ _
  have hDC:D+1 ≤ C:=by have hh:D+4 ≤ C:=le_max_right _ _;omega
  refine ⟨C,hC,?_⟩
  intro g n R x hx hdom hN
  have hdom₀:((C₀*(R+1):ℕ):ℝ)^C₀*(n+1:ℝ) ≤ g:=
    (mul_le_mul_of_nonneg_right (constant_power_mono C₀ C (R+1) (by omega) (by omega) hC₀C) (by positivity)).trans hdom
  have hgen:R+3 ≤ g:=unabsorbed_reconstruction_genus C R n g 0 hC (by simpa [huangOrder] using hdom)
  let W:ℝ:=(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*(1+x)^(2*R+2)*exp x
  have hW:0 ≤ W:=by dsimp [W];positivity
  have hsum:(∑e:AvailableRetainedEndpoint R n,
      |endpointPrefactor G e x*(endpointGiantBoundaryRatio G g e x-endpointPrefix G e g x)|) ≤
      W*(∑e:AvailableRetainedEndpoint R n,endpointCost B c e):=by
    rw [mul_sum]
    apply sum_le_sum
    intro e he
    calc
      _ ≤ (n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*endpointCost B c e*(1+x)^(2*R+2)*exp x:=herror R n g e x hx hdom₀
      _ = _:=by dsimp [W];ring
  have hlarge:W*(∑e:AvailableRetainedEndpoint R n,endpointCost B c e) ≤
      W*((C*(R+1):ℕ):ℝ)^(C*(R+1)):=
    mul_le_mul_of_nonneg_left ((hcost R n).trans (two_cost_power_mono D C (R+1) (by omega) hDC (by omega))) hW
  rw [actual_separating_kernel_remainder_identity G hgen hN x]
  calc
    _ ≤ |orderedSeparatingTail G g n (R+1) x|+
        |∑e:AvailableRetainedEndpoint R n,endpointPrefactor G e x*
          (endpointGiantBoundaryRatio G g e x-endpointPrefix G e g x)|:=abs_add_le _ _
    _ ≤ orderedSeparatingTail G g n (R+1) x+
        ∑e:AvailableRetainedEndpoint R n,|endpointPrefactor G e x*
          (endpointGiantBoundaryRatio G g e x-endpointPrefix G e g x)|:=by
      rw [abs_of_nonneg (actual_separating_tail_nonneg G g n (R+1) x)]
      exact add_le_add le_rfl (abs_sum_le_sum_abs _ _)
    _ ≤ orderedSeparatingTail G g n (R+1) x+W*((C*(R+1):ℕ):ℝ)^(C*(R+1)):=
      add_le_add le_rfl (hsum.trans hlarge)
    _ = _:=by dsimp [W];ring

/-- Source all-E separating-tail premise, with the retained error supplied by
our actual kernel proof rather than by a desired-bound field. -/
theorem actual_separating_kernel_allE (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P) :
    ∃C:ℕ,8 ≤ C ∧ ∀(g n R:ℕ)(x E:ℝ),0 ≤ x → 0 ≤ E →
      ((C*(R+1):ℕ):ℝ)^C*(n+1:ℝ) ≤ g → 2*R<ambientFactorialIndex g n →
      (∀y:ℝ,0 ≤ y → orderedSeparatingTail G g n (R+1) y ≤ E*exp y) →
      |orderedSeparatingTail G g n 0 x-
        ∑j∈Icc 1 R,separatingKernelCoefficient G n R j x/(g:ℝ)^j| ≤
        (E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*(R+1):ℕ):ℝ)^(C*(R+1)))*
          (1+x)^(2*R+2)*exp x := by
  obtain ⟨C,hC,hmain⟩:=actual_separating_kernel_uniform P G
  refine ⟨C,hC,?_⟩
  intro g n R x E hx hE hdom hN htail
  have hlen:(1:ℝ) ≤ (1+x)^(2*R+2):=one_le_pow₀ (by linarith)
  have hElen:E ≤ E*(1+x)^(2*R+2):=le_mul_of_one_le_right hE hlen
  have ht:orderedSeparatingTail G g n (R+1) x ≤ E*(1+x)^(2*R+2)*exp x:=
    (htail x hx).trans (mul_le_mul_of_nonneg_right hElen (exp_pos _).le)
  apply (hmain g n R x hx hdom hN).trans
  calc
    _ ≤ E*(1+x)^(2*R+2)*exp x+
        (n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*(R+1):ℕ):ℝ)^(C*(R+1))*(1+x)^(2*R+2)*exp x:=
      add_le_add ht le_rfl
    _ = _:=by ring

end WP.V5.Spectral.RetainedProof
