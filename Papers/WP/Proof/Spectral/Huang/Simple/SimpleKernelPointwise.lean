import Papers.WP.Proof.Spectral.Huang.Simple.NonseparatingCoefficientLimits
import Papers.WP.Proof.Spectral.Huang.SeparatingKernel.SeparatingKernelUniform

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External RawFollowup Finset Real

def simpleVolumeKernel {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)(g n:ℕ)(x:ℝ) : ℝ :=
  huangNonseparatingKernel G g n x+orderedSeparatingTail G g n 0 x

def simpleVolumeCoefficient {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)(n R j:ℕ)(x:ℝ) : ℝ :=
  nonseparatingVolumeCoefficient G n j x+separatingKernelCoefficient G n R j x

/-- The own actual simple-kernel assembly: only its independent nonseparating
local volume input is classical; the full separating component is proved. -/
theorem actual_simple_kernel_allE (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P) :
    ∃C:ℕ,8 ≤ C ∧ ∀(g n R:ℕ)(x E:ℝ),0 ≤ x → 0 ≤ E →
      ((C*(R+1):ℕ):ℝ)^C*(n+1:ℝ) ≤ g → 2*R<ambientFactorialIndex g n →
      (∀y:ℝ,0 ≤ y → orderedSeparatingTail G g n (R+1) y ≤ E*exp y) →
      |simpleVolumeKernel G g n x-simpleLeadingKernel x-
        ∑j∈Icc 1 R,simpleVolumeCoefficient G n R j x/(g:ℝ)^j| ≤
        (E+(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)*((C*(R+1):ℕ):ℝ)^(C*(R+1)))*
          (1+x)^(2*R+2)*exp x := by
  obtain ⟨u,hu,hnonsep,_hcoef⟩:=classical_nonseparating_local_volume G
  obtain ⟨v,hv,hsep⟩:=actual_separating_kernel_allE P G
  let D:=max u v
  let C:=D+4
  have hD:8 ≤ D:=hu.trans (le_max_left _ _)
  have hC:8 ≤ C:=by dsimp [C];omega
  have huD:u ≤ D:=le_max_left _ _
  have hvD:v ≤ D:=le_max_right _ _
  have hDC:D+1 ≤ C:=by dsimp [C];omega
  have hDC':D ≤ C:=by omega
  refine ⟨C,hC,?_⟩
  intro g n R x E hx hE hdom hN htail
  let r:=R+1
  let S:ℝ:=(n+1:ℝ)^(R+2)/(g:ℝ)^(R+1)
  let V:ℝ:=((D*r:ℕ):ℝ)^(D*r)
  let L:ℝ:=(1+x)^(2*R+2)*exp x
  have hS:0 ≤ S:=by dsimp [S];positivity
  have hL:0 ≤ L:=by dsimp [L];positivity
  have hdom' (c:ℕ)(hc:8 ≤ c)(hcD:c ≤ D) : ((c*r:ℕ):ℝ)^c*(n+1:ℝ) ≤ g:=
    (mul_le_mul_of_nonneg_right (constant_power_mono c C r (by omega) (by dsimp [r];omega)
      (hcD.trans hDC')) (by positivity)).trans hdom
  have hU:=hnonsep g n R x hx (hdom' u hu huD)
  have hV:=hsep g n R x E hx hE (hdom' v hv hvD) hN htail
  have huPow:((u*r:ℕ):ℝ)^(u*r) ≤ V:=full_cost_power_mono u D r (by omega) (by dsimp [r];omega) huD
  have hvPow:((v*r:ℕ):ℝ)^(v*r) ≤ V:=full_cost_power_mono v D r (by omega) (by dsimp [r];omega) hvD
  have hsPow:(n+1:ℝ)^(R+1) ≤ (n+1:ℝ)^(R+2):=pow_le_pow_right₀ (by norm_num) (by omega)
  have hUbound:|huangNonseparatingKernel G g n x-simpleLeadingKernel x-
      ∑j∈Icc 1 R,nonseparatingVolumeCoefficient G n j x/(g:ℝ)^j| ≤ S*V*L:=by
    apply hU.trans
    have hdiv:(n+1:ℝ)^(R+1)/(g:ℝ)^(R+1) ≤ S:=
      div_le_div_of_nonneg_right hsPow (by positivity)
    have hscale:=mul_le_mul hdiv huPow (by positivity) hS
    simpa only [L,mul_assoc] using mul_le_mul_of_nonneg_right hscale hL
  have hVbound:|orderedSeparatingTail G g n 0 x-
      ∑j∈Icc 1 R,separatingKernelCoefficient G n R j x/(g:ℝ)^j| ≤ (E+S*V)*L:=by
    apply hV.trans
    have hscale:E+S*((v*r:ℕ):ℝ)^(v*r) ≤ E+S*V:=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hvPow hS)
    simpa only [L,mul_assoc] using mul_le_mul_of_nonneg_right hscale hL
  have he: simpleVolumeKernel G g n x-simpleLeadingKernel x-
      ∑j∈Icc 1 R,simpleVolumeCoefficient G n R j x/(g:ℝ)^j =
      (huangNonseparatingKernel G g n x-simpleLeadingKernel x-
        ∑j∈Icc 1 R,nonseparatingVolumeCoefficient G n j x/(g:ℝ)^j)+
      (orderedSeparatingTail G g n 0 x-∑j∈Icc 1 R,separatingKernelCoefficient G n R j x/(g:ℝ)^j):=by
    unfold simpleVolumeKernel simpleVolumeCoefficient
    simp_rw [add_div]
    rw [sum_add_distrib]
    ring
  rw [he]
  calc
    _ ≤ |huangNonseparatingKernel G g n x-simpleLeadingKernel x-
          ∑j∈Icc 1 R,nonseparatingVolumeCoefficient G n j x/(g:ℝ)^j|+
        |orderedSeparatingTail G g n 0 x-∑j∈Icc 1 R,separatingKernelCoefficient G n R j x/(g:ℝ)^j|:=abs_add_le _ _
    _ ≤ S*V*L+(E+S*V)*L:=add_le_add hUbound hVbound
    _ = (E+S*(2*V))*L:=by ring
    _ ≤ (E+S*((C*r:ℕ):ℝ)^(C*r))*L:=mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (two_cost_power_mono D C r (by omega) hDC (by dsimp [r];omega)) hS)) hL
    _ = _:=by dsimp [S,L,r];ring

end WP.V5.Spectral.RetainedProof
