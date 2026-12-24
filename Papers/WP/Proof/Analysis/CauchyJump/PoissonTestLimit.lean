module

public import Papers.WP.Proof.Analysis.CauchyJump.ComplexResolventFamily
public import Papers.WP.Proof.Analysis.CauchyJump.PoissonApproximation

@[expose] public section

noncomputable section
open Set Filter TopologicalSpace
open scoped ContDiff Distributions Topology

namespace WP.V5.Task2.CriticalMoving.CauchyJump

def cutoffPoissonTest (χ φ : SupportTest) {h : ℝ} (hh : 0 < h) :
    𝓓_{cutoffCompact χ}(ℝ, ℝ) :=
  ⟨fun x ↦ χ x * poissonConvolution h φ x,
    χ.contDiff.mul (poissonConvolution_contDiff hh φ.contDiff φ.hasCompactSupport),
    fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport (f := χ) hx]⟩

def cutoffOriginalTest (χ φ : SupportTest) : 𝓓_{cutoffCompact χ}(ℝ, ℝ) :=
  ⟨fun x ↦ χ x * φ x, χ.contDiff.mul φ.contDiff,
    fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport (f := χ) hx]⟩

@[simp]
theorem cutoffPoissonTest_apply (χ φ : SupportTest) {h : ℝ} (hh : 0 < h) (x : ℝ) :
    cutoffPoissonTest χ φ hh x = χ x * poissonConvolution h φ x := rfl

@[simp]
theorem cutoffOriginalTest_apply (χ φ : SupportTest) (x : ℝ) :
    cutoffOriginalTest χ φ x = χ x * φ x := rfl

theorem iteratedDeriv_poisson_uniform_error (φ : SupportTest) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x,
      ‖iteratedDeriv n (poissonConvolution h φ) x - iteratedDeriv n φ x‖ < ε := by
  let f := iteratedDeriv n φ
  have hc := hasCompactSupport_iteratedDeriv_real φ.hasCompactSupport n
  have hd := contDiff_iteratedDeriv_real φ.contDiff n
  obtain ⟨B, hB⟩ := hd.continuous.bounded_above_of_compact_support hc
  let M := max 0 B
  have hM : 0 ≤ M := le_max_left _ _
  have hbound (x : ℝ) : ‖f x‖ ≤ M := (hB x).trans (le_max_right _ _)
  have hApprox := poissonConvolution_uniform_error
    (hc.uniformContinuous_of_continuous hd.continuous) hM hbound hε
  filter_upwards [self_mem_nhdsWithin, hApprox] with h hh hApprox
  intro x
  rw [iteratedDeriv_poissonConvolution hh φ.contDiff φ.hasCompactSupport]
  exact hApprox x

/-- Multiplying by the actual support cutoff yields convergence in all of
the original smooth test seminorms, for the exact Poisson kernel. -/
theorem cutoffPoissonTest_tendsto (χ φ : SupportTest) :
    Tendsto (fun h : ℝ ↦ if hh : 0 < h then cutoffPoissonTest χ φ hh else cutoffOriginalTest χ φ)
      (𝓝[>] 0) (𝓝 (cutoffOriginalTest χ φ)) := by
  let K := cutoffCompact χ
  let F (h : ℝ) : 𝓓_{K}(ℝ, ℝ) :=
    if hh : 0 < h then cutoffPoissonTest χ φ hh else cutoffOriginalTest χ φ
  change Tendsto F (𝓝[>] 0) (𝓝 (cutoffOriginalTest χ φ))
  apply (ContDiffMapSupportedIn.withSeminorms ℝ ℝ ℝ ⊤ K).tendsto_nhds F
    (cutoffOriginalTest χ φ) |>.mpr
  intro n ε hε
  obtain ⟨M, hM, hχM⟩ := χ.hasCompactSupport.exists_bound_iteratedFDeriv χ.contDiff n
  let C : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * M
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) hM
  let η := ε / (C + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have hCe : C * η < ε := by
    have hEq : (C + 1) * η = ε := by dsimp [η]; field_simp
    nlinarith only [hEq, hη]
  have hAll : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i ∈ Finset.range (n + 1), ∀ x,
      ‖iteratedDeriv (n - i) (poissonConvolution h φ) x - iteratedDeriv (n - i) φ x‖ < η :=
    (Finset.range (n + 1)).eventually_all.2 fun i _ ↦ iteratedDeriv_poisson_uniform_error φ (n - i) hη
  filter_upwards [self_mem_nhdsWithin, hAll] with h hh hDiff
  have hh0 : 0 < h := hh
  apply lt_of_le_of_lt _ hCe
  apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ
    (mul_nonneg hC hη.le) n (F h - cutoffOriginalTest χ φ)).mpr
  intro x _
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hEq : ((F h - cutoffOriginalTest χ φ : 𝓓_{K}(ℝ, ℝ)) : ℝ → ℝ) =
      (χ : ℝ → ℝ) * (poissonConvolution h φ - (φ : ℝ → ℝ)) := by
    funext y
    simp only [F, dite_eq_left hh0, FunLike.coe_sub, Pi.sub_apply, Pi.mul_apply, mul_sub]
    change χ y * poissonConvolution h φ y - χ y * φ y = _
    rfl
  rw [hEq]
  have hχd : ContDiffAt ℝ n (χ : ℝ → ℝ) x :=
    (χ.contDiff.of_le (by simp)).contDiffAt
  have hPd : ContDiff ℝ (⊤ : ℕ∞) (poissonConvolution h φ) :=
    poissonConvolution_contDiff hh0 φ.contDiff φ.hasCompactSupport
  have hFd : ContDiffAt ℝ n (poissonConvolution h φ - (φ : ℝ → ℝ)) x :=
    ((hPd.sub φ.contDiff).of_le (by simp)).contDiffAt
  rw [iteratedDeriv_mul hχd hFd]
  apply (norm_sum_le _ _).trans
  have hTerm (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      ‖(n.choose i : ℝ) * iteratedDeriv i χ x *
          iteratedDeriv (n - i) (poissonConvolution h φ - (φ : ℝ → ℝ)) x‖ ≤
        ((n.choose i : ℝ) * M) * η := by
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hb : ‖iteratedDeriv i χ x‖ ≤ M := by
      rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hχM i hi' x
    have hPd' : ContDiffAt ℝ (n - i : ℕ) (poissonConvolution h φ) x :=
      (hPd.of_le (by simp)).contDiffAt
    have hφd : ContDiffAt ℝ (n - i : ℕ) (φ : ℝ → ℝ) x :=
      (φ.contDiff.of_le (by simp)).contDiffAt
    rw [iteratedDeriv_sub hPd' hφd, norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) (hDiff i hi x).le
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hM)
  exact (Finset.sum_le_sum hTerm).trans_eq (Finset.sum_mul _ _ _).symm

end WP.V5.Task2.CriticalMoving.CauchyJump
