import Papers.WP.Proof.Spectral.Huang.RecordSource.AuxiliaryBoundarySource
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierGeometry
import Papers.WP.Proof.HigherOrder.InverseLimitCoefficients

/-! Independent original Huang local nonseparating volume component.
Primary full text arXiv:2611.01477v1 printedp36, complete Proposition4.7 proof:
its nonseparating paragraph expressly states (4.10) under [C(R+1)]^C*(n+1),
using local Lemma4.1, a genus shift by one and the scalar/boundary product.
This does not weaken the whole printed Proposition4.4 s^8 threshold.
The coefficient growth is the independent (3.5), printedp15 and full proofp16.
No simple repetition integral, WP expectation, retained tail, canonical orbital
kappa, count or limit is asserted by this local volume input. -/
noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External Finset Real

def simpleLeadingKernel (x:ℝ) : ℝ :=
  if x=0 then 1 else (2*Real.sinh (x/2)/x)^2

/-- Actual inverse-genus coefficients, independent of every expansion theorem. -/
def nonseparatingVolumeCoefficient {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (n j:ℕ)(x:ℝ) : ℝ :=
  WP.HigherOrder.inverseLimitCoefficient
    (fun i=>huangNonseparatingKernel G (i+3) n x) (fun i=>((i+3:ℕ):ℝ)) j

/-- Original continuous coefficient family, before the separately proved
identification with actual inverse-genus limits. Section4 p29 explicitly has
n≥0; Lemma4.1 p30 explicitly includes the scalar P_{G,0}. The nonseparating
boundary marked count is p=n+2≥2, so n=0 is within this local input. -/
theorem original_nonseparating_volume_exists {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P) :
    ∃u:ℕ→ℕ→ℝ→ℝ,∃C:ℕ,8 ≤ C ∧
      (∀(n:ℕ)(x:ℝ),0 ≤ x → u n 0 x=simpleLeadingKernel x) ∧
      (∀(g n R:ℕ)(x:ℝ),0 ≤ x → ((C*(R+1):ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
        |huangNonseparatingKernel G g n x-simpleLeadingKernel x-
          ∑j∈Icc 1 R,u n j x/(g:ℝ)^j| ≤
          (n+1:ℝ)^(R+1)/(g:ℝ)^(R+1)*((C*(R+1):ℕ):ℝ)^(C*(R+1))*
            (1+x)^(2*R+2)*exp x) ∧
      ∀(n j:ℕ),1 ≤ j → ∀x:ℝ,0 ≤ x →
        |u n j x| ≤
          ((C*(j+1)*(n+1):ℕ):ℝ)^(C*(j+1))*(1+x)^(C*(j+1))*exp x := by
  have hprofile (x : ℝ) : boundaryFactor 0 x ^ 2 = simpleLeadingKernel x := by
    rw [(boundary_factor_endpoints x).1]
    unfold simpleLeadingKernel
    by_cases hx : x = 0
    · simp [hx]
    · rw [ite_eq_right hx, ite_eq_right hx]
      congr 1
      field_simp [hx]
  simpa only [hprofile] using WP.V5.Spectral.RecordsProof.original_nonseparating_volume_exists_from_shifted G

end WP.V5.Spectral.RetainedProof
