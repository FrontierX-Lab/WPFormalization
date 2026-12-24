import Papers.WP.Proof.Coefficients.V5DenseCapRoot.UniformLimit
import Papers.WP.Proof.Marked.ExternalBoundaryContinuity
import Papers.WP.Proof.Analysis.CriticalParameterAsymptotics

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.BoundedCapRoot
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts
open scoped Topology BigOperators

/-- A fixed cap/inherited cusp subtraction and fixed root marking do not
alter the actual dense regime. The natural subtraction is treated literally. -/
theorem dense_sub_add_nat (n : ℕ → ℕ) (hn : DenseGrowth n) (q c : ℕ) :
    DenseGrowth (fun g => n g-q+c) := by
  have hlow : Tendsto (fun g : ℕ => (n g : ℝ)/(g : ℝ)-(q : ℝ)) atTop atTop :=
    by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(q : ℝ)) hn
  apply tendsto_atTop_mono' atTop _ hlow
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with g hg
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hq : (q : ℝ)/(g : ℝ) ≤ q := div_le_self (Nat.cast_nonneg _) hgR
  have hNat : (n g : ℝ)-(q : ℝ) ≤ ((n g-q+c : ℕ) : ℝ) := by
    by_cases hqn : q ≤ n g
    · rw [Nat.cast_add,Nat.cast_sub hqn]
      have hc := Nat.cast_nonneg (α := ℝ) c
      linarith
    · have hqnR : (n g : ℝ) ≤ q := by exact_mod_cast (show n g ≤ q by omega)
      have hc := Nat.cast_nonneg (α := ℝ) (n g-q+c)
      linarith
  calc
    _ ≤ (n g : ℝ)/(g : ℝ)-(q : ℝ)/(g : ℝ) := sub_le_sub_left hq _
    _ = ((n g : ℝ)-(q : ℝ))/(g : ℝ) := (sub_div _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right hNat (Nat.cast_nonneg _)

/-- Original boundary profile factors approach their critical endpoint
uniformly in arbitrary varying lengths from the full box. -/
theorem critical_boundary_profile_ratio (n : ℕ → ℕ) (hn : DenseGrowth n)
    (p : ℕ) (L0 : ℝ) (Ls : ℕ → Fin p → ℝ)
    (hLs : ∀ g i, Ls g i ∈ Icc (0 : ℝ) L0) :
    Tendsto (fun g => (∏ i, boundaryFactor (densityY ((n g : ℝ)/(g : ℝ))) (Ls g i)) /
      (∏ i, boundaryFactor y₀ (Ls g i))) atTop (𝓝 1) := by
  have hY := (Analysis.densityY_tendsto_critical.comp hn).mono_right nhdsWithin_le_nhds
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := boundaryFactor_product_uniform_relative_continuity p L0 (ε/2) (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp hY δ hδ] with g hg
  have hparam : densityY ((n g : ℝ)/(g : ℝ)) ∈ Icc (0 : ℝ) y₀ :=
    ⟨(Analysis.densityY_spec _ (by positivity)).1.1,(Analysis.densityY_spec _ (by positivity)).1.2.le⟩
  have hh := hmod _ hparam y₀ ⟨y₀_pos.le,le_refl _⟩ (Ls g) (hLs g)
    (by simpa only [Real.dist_eq,Function.comp_apply] using hg)
  rw [Real.dist_eq]
  exact hh.trans_lt (half_lt_self hε)

end WP.V5.Stage1.BoundedCapRoot
