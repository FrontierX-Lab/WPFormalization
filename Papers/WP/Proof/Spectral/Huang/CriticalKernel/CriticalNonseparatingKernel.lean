import Papers.WP.Proof.Spectral.Huang.Simple.NonseparatingCoefficientLimits
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalRecordDomain

noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External Filter Finset Real
open scoped Topology

/-- The already source-verified all-n local nonseparating producer yields
its smaller cusp degree on the v5 critical envelope. No new admission. -/
theorem critical_nonseparating_kernel_error {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (M : ℝ) (hM : 0 < M) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℕ, 8 ≤ C ∧ ∀ᶠ g : ℕ in atTop, ∀ n R : ℕ,
      (n+1 : ℝ) ≤ M*sqrt g → ((R+1 : ℕ) : ℝ) ≤ (g : ℝ)^θ →
      ∀ x : ℝ, 0 ≤ x →
      |huangNonseparatingKernel G g n x-simpleLeadingKernel x-
        ∑ j ∈ Icc 1 R, nonseparatingVolumeCoefficient G n j x/(g : ℝ)^j| ≤
        (n+1 : ℝ)^(R+1)/(g : ℝ)^(R+1)*((C*(R+1) : ℕ) : ℝ)^(C*(R+1))*
          (1+x)^(2*R+2)*exp x := by
  obtain ⟨C, hC, hlocal, _hgrowth⟩ := classical_nonseparating_local_volume G
  let θ := 1/(4*(C : ℝ))
  have hCR : 0 < (C : ℝ) := by exact_mod_cast (show 0 < C by omega)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθC : θ*(C : ℝ) < 1/2 := by
    have he : θ*(C : ℝ)=1/4 := by dsimp [θ]; field_simp
    rw [he]
    norm_num
  refine ⟨θ, hθ, C, hC, ?_⟩
  filter_upwards [critical_record_genus_domain_nat M θ C hM hθC] with g hg
  intro n R hn ht x hx
  exact hlocal g n R x hx (hg n (R+1) hn ht)

end WP.V5.Spectral.RetainedProof
