import Papers.WP.Proof.Coefficients.V5DenseCapRoot.Terms
import Papers.WP.Proof.Coefficients.V5ActualBoundaryGraph.CapValue
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.CapRoot
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts WP.External
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.CapProductTails
open scoped Topology BigOperators

def weightedCapRootTerm (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (g n a0 c j : ℕ) : ℝ :=
  PowerSeries.coeff j (capProductSeries P G b p L) * primitiveSaddleX g n ^ j *
    rootCoefficientTerm P g n a0 c j

theorem weighted_cap_root_tendsto (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (a0 c : ℕ) (hc : c=1 ∨ c=2) (j : ℕ) :
    Tendsto (fun g => weightedCapRootTerm P G b p L g (n g) a0 c j) atTop
      (𝓝 (PowerSeries.coeff j (capProductSeries P G b p L) * xCritical^j)) := by
  have hx := (dense_saddle_tendsto_left n hn).mono_right nhdsWithin_le_nhds
  have ht := ((hx.pow j).const_mul (PowerSeries.coeff j (capProductSeries P G b p L))).mul
    (root_term_tendsto_one P n hn a0 c j hc)
  simpa only [weightedCapRootTerm,mul_one] using ht

/-- Cap truncation is removed on the actual same-G WP series, by the
proved critical summable tail and a uniform ALL-index root point-mass bound.
There is no coefficient estimate or exchange-of-limits premise. -/
theorem actual_cap_root_tsum_limit (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (L : ∀ i, Fin (p i) → ℝ)
    (hL : ∀ i t, L i t ∈ Icc (0 : ℝ) L0)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (a0 c : ℕ) (hc : c=1 ∨ c=2) :
    Tendsto (fun g => ∑' j : ℕ, weightedCapRootTerm P G b p L g (n g) a0 c j)
      atTop (𝓝 (capProductValue P G b p L xCritical)) := by
  obtain ⟨C,hC,hcap⟩ := cap_product_real_majorant P G b p hp hp2 L0 hL0
  obtain ⟨K,hK,hroot⟩ := root_term_uniform_bound P n hn a0 c hc
  have hmajor := (powerTail_summable (-3/2) (by norm_num)).mul_left (C*K)
  apply tendsto_tsum_of_dominated_convergence hmajor
    (weighted_cap_root_tendsto P G b p L n hn a0 c hc)
  filter_upwards [hroot,eventually_ge_atTop (1 : ℕ),
      (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hrg hg hng
  intro j
  have hx := general_planar_saddle_mem g (n g) hg hng
  have hb := hcap L hL (primitiveSaddleX g (n g)) ⟨hx.1.le,hx.2.le⟩ j
  have hr := hrg j
  have hnn : 0 ≤ weightedCapRootTerm P G b p L g (n g) a0 c j :=
    mul_nonneg hb.1 hr.1
  rw [Real.norm_eq_abs,abs_of_nonneg hnn]
  calc
    _ ≤ (C*powerTail (-3/2) j)*K := mul_le_mul hb.2 hr.2 hr.1 (hb.1.trans hb.2)
    _ = _ := by ring

end WP.V5.Stage1.CapRoot
