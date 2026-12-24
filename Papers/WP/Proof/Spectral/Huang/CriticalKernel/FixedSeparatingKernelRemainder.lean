import Papers.WP.Proof.Spectral.Huang.Identification.FixedAllTailBoundsActual
import Papers.WP.Proof.Spectral.Huang.Identification.FiniteOrbitalSeries
import Papers.WP.Proof.Spectral.Huang.Identification.FinitePrefixUniqueness
import Papers.WP.Proof.Spectral.Huang.SeparatingKernel.SeparatingKernelUniform

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup CoefficientIdentification
  Filter Finset Real
open scoped Topology

def separatingKernelSeries {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (n R : ℕ) (x : ℝ) (j : ℕ) : ℝ := if j=0 then 0 else separatingKernelCoefficient G n R j x

lemma separatingKernelSeries_sum {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (n R : ℕ) (x g : ℝ) :
    (∑ j ∈ range (R+1), separatingKernelSeries G n R x j/g^j) =
      ∑ j ∈ Icc 1 R, separatingKernelCoefficient G n R j x/g^j := by
  simpa only [separatingKernelSeries, zero_add] using
    real_series_range_sum (fun j => separatingKernelCoefficient G n R j x) 0 g R

theorem actual_separating_fixed_remainder {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (n R : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∃ D : ℝ, 0 < D ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀, 0 < (g : ℝ) ∧
      |orderedSeparatingTail G g n 0 x -
        ∑ j ∈ range (R+1), separatingKernelSeries G n R x j/(g : ℝ)^j| ≤ D/(g : ℝ)^(R+1) := by
  obtain ⟨K, hK, htail⟩ := actual_fixed_separating_tail_from_numerics P G
    raw_tail_domain_eventually polynomial_exp_decay_eventually n R
  obtain ⟨C, _hC, hkernel⟩ := actual_separating_kernel_uniform P G
  let V : ℝ := ((C*(R+1) : ℕ) : ℝ)^(C*(R+1))
  let L := (1+x)^(2*R+2)*exp x
  let D := K*exp x+(n+1 : ℝ)^(R+2)*V*L
  have hD : 0 ≤ D := by dsimp [D, L, V]; positivity
  have hdom : ∀ᶠ g : ℕ in atTop, ((C*(R+1) : ℕ) : ℝ)^C*(n+1 : ℝ) ≤ (g : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  have he : ∀ᶠ g : ℕ in atTop, 0 < (g : ℝ) ∧
      |orderedSeparatingTail G g n 0 x -
        ∑ j ∈ range (R+1), separatingKernelSeries G n R x j/(g : ℝ)^j| ≤ (D+1)/(g : ℝ)^(R+1) := by
    filter_upwards [htail, hdom, eventually_ge_atTop (R+3)] with g ht hd hg
    have hN : 2*R < ambientFactorialIndex g n := by unfold ambientFactorialIndex; omega
    have hmain := hkernel g n R x hx hd hN
    refine ⟨by exact_mod_cast (show 0 < g by omega), ?_⟩
    rw [separatingKernelSeries_sum]
    calc
      _ ≤ orderedSeparatingTail G g n (R+1) x+(n+1 : ℝ)^(R+2)/(g : ℝ)^(R+1)*V*L := by
        simpa only [V, L, mul_assoc] using hmain
      _ ≤ K/(g : ℝ)^(R+1)*exp x+(n+1 : ℝ)^(R+2)/(g : ℝ)^(R+1)*V*L :=
        add_le_add (ht x hx) le_rfl
      _ = D/(g : ℝ)^(R+1) := by dsimp [D]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨g₀, hg₀⟩ := eventually_atTop.mp he
  exact ⟨D+1, by positivity, g₀, hg₀⟩

end WP.V5.Spectral.RetainedProof
