import Papers.WP.Proof.Spectral.Huang.IntrinsicKernel.IntrinsicKernelError
import Papers.WP.Proof.Spectral.Huang.Identification.FixedAllTailBoundsActual
import Papers.WP.Proof.Spectral.Huang.Identification.FiniteOrbitalSeries
import Papers.WP.Proof.Spectral.Huang.Identification.FinitePrefixUniqueness

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.V5.Spectral.RawFollowup CoefficientIdentification
  Filter Finset Real
open scoped Topology

def retainedKernelSeries {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (p : CarrierPattern k) (n h a R : ℕ) (x : Fin k → ℝ) (j : ℕ) : ℝ :=
  if j=0 then 0 else retainedKernelCoefficient G p n h a R j x

lemma retainedKernelSeries_sum {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (p : CarrierPattern k) (n h a R : ℕ) (x : Fin k → ℝ) (g : ℝ) :
    (∑ j ∈ range (R+1), retainedKernelSeries G p n h a R x j / g^j) =
      ∑ j ∈ Icc 1 R, retainedKernelCoefficient G p n h a R j x / g^j := by
  simpa only [retainedKernelSeries, zero_add] using
    real_series_range_sum (fun j => retainedKernelCoefficient G p n h a R j x) 0 g R

lemma carrierPattern_slots_pos {k : ℕ} (p : CarrierPattern k) : 1 ≤ k := by
  obtain ⟨B, hB⟩ := p.blocks_nonempty
  obtain ⟨i, _hi⟩ := p.block_nonempty ⟨B, hB⟩
  have hi := i.isLt
  omega

/-- The actual pointwise kernel has a genuine finite inverse-genus remainder
at every order. All positive-tail estimates are proved earlier raw sums;
no coefficient consistency or desired asymptotic is a premise. -/
theorem actual_pattern_fixed_remainder {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k : ℕ} (p : CarrierPattern k) (n h a R : ℕ) (hst : 3 ≤ 2*h+a+k)
    (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ D : ℝ, 0 < D ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀, 0 < (g : ℝ) ∧
      |actualCarrierKernel G p g n h a x -
        ∑ j ∈ range (R+1), retainedKernelSeries G p n h a R x j / (g : ℝ)^j| ≤
          D / (g : ℝ)^(R+1) := by
  obtain ⟨K, hK, htail⟩ := actual_fixed_pattern_tail_from_numerics P G
    raw_tail_domain_eventually polynomial_exp_decay_eventually n h a k R
      (carrierPattern_slots_pos p) hst
  obtain ⟨C, hC, hkernel⟩ := actual_kernel_intrinsic_error P G
  let t := intrinsicKernelOrder R h a k
  let V : ℝ := ((C*t : ℕ) : ℝ)^(C*t)
  let Λ := ∑ i, x i
  let L₀ := (1+Λ)^k * exp Λ
  let L₁ := (1+Λ)^(2*t) * exp Λ
  let D := L₀*K + (n+1 : ℝ)^(R+2)*V*L₁
  have hΛ : 0 ≤ Λ := sum_nonneg (fun i _hi => hx i)
  have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; positivity
  have hD : 0 ≤ D := by dsimp [D, L₀, L₁, V]; positivity
  have hdom : ∀ᶠ g : ℕ in atTop, ((C*t : ℕ) : ℝ)^C * (n+1 : ℝ) ≤ (g : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)
  have he : ∀ᶠ g : ℕ in atTop, 0 < (g : ℝ) ∧
      |actualCarrierKernel G p g n h a x -
        ∑ j ∈ range (R+1), retainedKernelSeries G p n h a R x j / (g : ℝ)^j| ≤
          (D+1) / (g : ℝ)^(R+1) := by
    filter_upwards [htail p, hdom, eventually_ge_atTop (R+3)] with g ht hd hg
    have hg3 : 3 ≤ g := by omega
    have hN : 2*R < ambientFactorialIndex g n := by unfold ambientFactorialIndex; omega
    have hmain := hkernel p g n h a R hd hst hN x hx
    have hboundary : patternBoundaryTail G p g n h a R x ≤ L₀ * (K / (g : ℝ)^(R+1)) :=
      (patternBoundaryTail_upper G p g n h a R x (carrierPattern_slots_pos p) hst hx).trans
        (mul_le_mul_of_nonneg_left ht hL₀)
    refine ⟨by exact_mod_cast (show 0 < g by omega), ?_⟩
    rw [retainedKernelSeries_sum]
    calc
      _ ≤ patternBoundaryTail G p g n h a R x +
          (n+1 : ℝ)^(R+2)/(g : ℝ)^(R+1)*V*L₁ := by
        simpa only [V, L₁, Λ, t, mul_assoc] using hmain
      _ ≤ L₀ * (K / (g : ℝ)^(R+1)) + (n+1 : ℝ)^(R+2)/(g : ℝ)^(R+1)*V*L₁ :=
        add_le_add hboundary le_rfl
      _ = D / (g : ℝ)^(R+1) := by dsimp [D]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨g₀, hg₀⟩ := eventually_atTop.mp he
  exact ⟨D+1, by positivity, g₀, hg₀⟩

end WP.V5.Spectral.RetainedProof
