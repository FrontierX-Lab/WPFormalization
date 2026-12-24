import Papers.WP.Proof.Coefficients.V5CapProductTails.ActualCaps
import Mathlib.Analysis.Normed.Group.InfiniteSum

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.CapProductTails
open Set Filter WP.External WP.V5.Stage1.BoundaryGraph
open scoped Topology BigOperators

lemma actual_cap_product_norm_majorant (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ∀ i, Fin (p i) → ℝ,
      (∀ i t, L i t ∈ Icc (0 : ℝ) L₀) → ∀ z : ℂ, ‖z‖ ≤ xCritical → ∀ j : ℕ,
      ‖((PowerSeries.coeff j (∏ i, boundarySeries P G 0 (p i) (L i)) : ℝ) : ℂ) * z^j‖ ≤
        C * powerTail (-3/2 : ℝ) j := by
  obtain ⟨C,hC,hbound⟩ := mixed_cap_product_tail P G b p hp hp2 L₀ hL₀
  refine ⟨C,hC,?_⟩
  intro L hL z hz j
  have hb := hbound L hL j
  have hcoef : 0 ≤ PowerSeries.coeff j (∏ i, boundarySeries P G 0 (p i) (L i)) :=
    nonneg_of_mul_nonneg_left hb.1 (pow_pos Analysis.xCritical_pos_parameter _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hcoef,norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz j) hcoef).trans hb.2

/-- Actual cap-product truncation is uniform on every fixed boundary box and
the full closed critical disk. This is a theorem about the same computed WP
coefficients, not a family of freely supplied convergent cap series. -/
theorem actual_cap_product_uniform_truncation (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (b : ℕ) (p : Fin b → ℕ)
    (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2) (L₀ : ℝ) (hL₀ : 0 ≤ L₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ L : ∀ i, Fin (p i) → ℝ,
      (∀ i t, L i t ∈ Icc (0 : ℝ) L₀) → ∀ z : ℂ, ‖z‖ ≤ xCritical →
      Summable (fun j : ℕ =>
        ‖((PowerSeries.coeff (j+M) (∏ i, boundarySeries P G 0 (p i) (L i)) : ℝ) : ℂ) * z^(j+M)‖) ∧
      (∑' j : ℕ,
        ‖((PowerSeries.coeff (j+M) (∏ i, boundarySeries P G 0 (p i) (L i)) : ℝ) : ℂ) * z^(j+M)‖) ≤ ε := by
  obtain ⟨C,_hC,hbound⟩ := actual_cap_product_norm_majorant P G b p hp hp2 L₀ hL₀
  have hs : Summable (fun j : ℕ => C * powerTail (-3/2 : ℝ) j) :=
    (powerTail_summable (-3/2) (by norm_num)).mul_left C
  have ht := tendsto_sum_nat_add (fun j : ℕ => C * powerTail (-3/2 : ℝ) j)
  obtain ⟨M,hM⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨M,?_⟩
  intro L hL z hz
  have hdom : Summable (fun j : ℕ => C * powerTail (-3/2 : ℝ) (j+M)) :=
    (summable_nat_add_iff M).mpr hs
  have hnorms : Summable (fun j : ℕ =>
      ‖((PowerSeries.coeff (j+M) (∏ i, boundarySeries P G 0 (p i) (L i)) : ℝ) : ℂ) * z^(j+M)‖) :=
    Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => hbound L hL z hz (j+M)) hdom
  exact ⟨hnorms,(hnorms.tsum_le_tsum (fun j => hbound L hL z hz (j+M)) hdom).trans hM.le⟩

end WP.V5.Stage1.CapProductTails
