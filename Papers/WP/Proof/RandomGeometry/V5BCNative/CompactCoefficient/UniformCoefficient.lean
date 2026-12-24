import Papers.WP.Proof.RandomGeometry.V5BCNative.CompactCoefficient.Pointwise
import Papers.WP.Proof.RandomGeometry.V5BCNative.CompactCoefficient.UniformGrid

/-! OWN uniform upgrade for the actual coefficients. Absolute convergence
uses the existing native empty-cell endpoint pi. Relative convergence is
stated ONLY on a FIXED [0,T] with T<pi, where H has a positive lower bound.
No shrinking cutoff or growing-prefix convergence rate is assumed. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.V5.Brownian.BC.CompactCoefficient
open Common

theorem H_antitone_closed : AntitoneOn H (Icc 0 Real.pi) := by
  intro θ hθ φ hφ hθφ
  apply le_of_tendsto_of_tendsto (scaledTreeCoefficient_pointwise_closed φ hφ)
    (scaledTreeCoefficient_pointwise_closed θ hθ)
  exact Eventually.of_forall (fun N => scaledTreeCoefficient_antitone N hθ.1 hφ.1 hθφ)

theorem scaledTreeCoefficient_uniform_absolute :
    ∀ ε : ℝ, 0<ε → ∀ᶠ N : ℕ in atTop, ∀ θ∈Icc 0 Real.pi,
      |scaledTreeCoefficient N θ-H θ|<ε :=
  antitone_pointwise_uniform_Icc scaledTreeCoefficient H 0 Real.pi Real.pi_pos.le
    (fun N => (scaledTreeCoefficient_antitone N).mono (fun _ h => h.1))
    continuous_H.continuousOn scaledTreeCoefficient_pointwise_closed

theorem scaledTreeCoefficient_tendstoUniformlyOn :
    TendstoUniformlyOn scaledTreeCoefficient H atTop (Icc 0 Real.pi) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [scaledTreeCoefficient_uniform_absolute ε hε] with N hN
  intro θ hθ
  simpa only [Real.dist_eq,abs_sub_comm] using hN θ hθ

def normalizedTreeCoefficient (N : ℕ) (θ : ℝ) : ℝ :=
  xiCrit^N*(treeCoefficient N θ).toReal/(H θ*coefficientConstant*(N:ℝ)^(-((3:ℝ)/2)))

theorem normalizedTreeCoefficient_eq_scaled_div (N : ℕ) (θ : ℝ) :
    normalizedTreeCoefficient N θ=scaledTreeCoefficient N θ/H θ := by
  unfold normalizedTreeCoefficient scaledTreeCoefficient
  rw [div_div]
  congr 1
  ring

theorem H_compact_lower (T : SpineType) (θ : ℝ) (hθ : θ∈Icc 0 T.val) :
    0<H T.val ∧ H T.val≤H θ := by
  refine ⟨?_,?_⟩
  · rw [←legacy_H]
    exact WP.V5.BC.criticalH_pos _ T.property
  · exact H_antitone_closed ⟨hθ.1,hθ.2.trans T.property.2.le⟩
      ⟨T.property.1,T.property.2.le⟩ hθ.2

theorem normalizedTreeCoefficient_uniform_compact (T : SpineType) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ N : ℕ in atTop, ∀ θ∈Icc 0 T.val,
      |normalizedTreeCoefficient N θ-1|<ε := by
  intro ε hε
  have hHT : 0<H T.val := by rw [←legacy_H]; exact WP.V5.BC.criticalH_pos _ T.property
  filter_upwards [scaledTreeCoefficient_uniform_absolute (ε*H T.val) (mul_pos hε hHT)] with N hN
  intro θ hθ
  have hLower := (H_compact_lower T θ hθ).2
  have hH : 0<H θ := hHT.trans_le hLower
  have he : normalizedTreeCoefficient N θ-1=(scaledTreeCoefficient N θ-H θ)/H θ := by
    rw [normalizedTreeCoefficient_eq_scaled_div,sub_div,div_self hH.ne']
  rw [he,abs_div,abs_of_pos hH]
  apply (div_lt_iff₀ hH).mpr
  exact (hN θ ⟨hθ.1,hθ.2.trans T.property.2.le⟩).trans_le
    (mul_le_mul_of_nonneg_left hLower hε.le)

theorem normalizedTreeCoefficient_tendstoUniformlyOn (T : SpineType) :
    TendstoUniformlyOn normalizedTreeCoefficient (fun _ => (1:ℝ)) atTop (Icc 0 T.val) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [normalizedTreeCoefficient_uniform_compact T ε hε] with N hN
  intro θ hθ
  simpa only [Real.dist_eq,abs_sub_comm] using hN θ hθ

end WP.V5.Brownian.BC.CompactCoefficient
