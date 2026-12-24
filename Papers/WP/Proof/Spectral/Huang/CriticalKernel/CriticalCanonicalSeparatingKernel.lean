import Papers.WP.Proof.Spectral.Huang.CriticalKernel.SeparatingCoefficientConsistency
import Papers.WP.Proof.Spectral.Huang.IntrinsicKernel.CriticalIntrinsicCarrierError
import Papers.WP.Proof.Spectral.Huang.Critical.CriticalSeparatingTail

noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup Filter Finset Real
open scoped Topology

theorem critical_canonical_separating_kernel_error {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (M : ℝ) (hM : 0 < M) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℕ, 8 ≤ C ∧ ∀ᶠ g : ℕ in atTop, ∀ n R : ℕ,
      (n+1 : ℝ) ≤ M*sqrt g → ((R+1 : ℕ) : ℝ) ≤ (g : ℝ)^θ →
      ∀ x : ℝ, 0 ≤ x →
      |orderedSeparatingTail G g n 0 x-
        ∑ j ∈ Icc 1 R, canonicalSeparatingKernelCoefficient G n j x/(g : ℝ)^j| ≤
        (n+1 : ℝ)^(R+2)/(g : ℝ)^(R+1)*((C*(R+1) : ℕ) : ℝ)^(C*(R+1))*
          (1+x)^(2*R+2)*exp x := by
  obtain ⟨C₀, hC₀, hkernel⟩ := actual_separating_kernel_uniform P G
  have hC₀R : 0 < (C₀ : ℝ) := by exact_mod_cast (show 0 < C₀ by omega)
  obtain ⟨θ, hθ, hθall⟩ := exists_between
    (show (0 : ℝ) < min (1/4) (min (1/(512*M^2)) (1/(2*(C₀ : ℝ)))) by positivity)
  have hquarter : θ < 1/4 := (lt_min_iff.mp hθall).1
  have hsmall : θ < 1/(512*M^2) := (lt_min_iff.mp (lt_min_iff.mp hθall).2).1
  have hθC : θ*(C₀ : ℝ) < 1/2 := by
    have hh := mul_lt_mul_of_pos_right (lt_min_iff.mp (lt_min_iff.mp hθall).2).2 hC₀R
    have he : 1/(2*(C₀ : ℝ))*(C₀ : ℝ)=1/2 := by field_simp
    rwa [he] at hh
  obtain ⟨D, hD, htail⟩ := critical_ordered_separating_tail G M θ hM hθ hquarter hsmall
  let C := max C₀ D+1
  have hC : 8 ≤ C := by dsimp [C]; omega
  refine ⟨θ, hθ, C, hC, ?_⟩
  filter_upwards [htail, critical_record_genus_domain_nat M θ C₀ hM hθC] with g hg hdomain
  intro n R hn ht x hx
  have hd := hdomain n (R+1) hn ht
  have hgrec := unabsorbed_reconstruction_genus C₀ R n g 0 hC₀
    (by simpa only [huangOrder, Nat.ceil_zero, Nat.add_zero] using hd)
  have hN : 2*R < ambientFactorialIndex g n := by unfold ambientFactorialIndex; omega
  have hmain := hkernel g n R x hx hd hN
  rw [canonical_separating_expansion G g n R x hx] at hmain
  let W : ℝ := (n+1 : ℝ)^(R+2)/(g : ℝ)^(R+1)*(1+x)^(2*R+2)*exp x
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hL : (1 : ℝ) ≤ (1+x)^(2*R+2) := one_le_pow₀ (by linarith)
  have htail' : orderedSeparatingTail G g n (R+1) x ≤ W*((D*(R+1) : ℕ) : ℝ)^(D*(R+1)) := by
    calc
      _ ≤ ((D*(R+1) : ℕ) : ℝ)^(D*(R+1))/(g : ℝ)^(R+1)*(n+1 : ℝ)^(R+2)*exp x := by
        simpa only [Nat.add_assoc] using hg n (R+1) (by omega) hn ht x hx
      _ ≤ (((D*(R+1) : ℕ) : ℝ)^(D*(R+1))/(g : ℝ)^(R+1)*(n+1 : ℝ)^(R+2)*exp x)*
          (1+x)^(2*R+2) := le_mul_of_one_le_right (by positivity) hL
      _ = _ := by dsimp [W]; ring
  apply hmain.trans
  calc
    _ ≤ W*((D*(R+1) : ℕ) : ℝ)^(D*(R+1)) + W*((C₀*(R+1) : ℕ) : ℝ)^(C₀*(R+1)) := by
      apply add_le_add htail'
      apply le_of_eq
      dsimp [W]
      ring
    _ = W*(((C₀*(R+1) : ℕ) : ℝ)^(C₀*(R+1))+((D*(R+1) : ℕ) : ℝ)^(D*(R+1))) := by ring
    _ ≤ W*((C*(R+1) : ℕ) : ℝ)^(C*(R+1)) :=
      mul_le_mul_of_nonneg_left (intrinsic_two_costs_absorbed C₀ D (R+1) (by omega) (by omega) (by omega)) hW
    _ = _ := by dsimp [W]; ring

end WP.V5.Spectral.RetainedProof
