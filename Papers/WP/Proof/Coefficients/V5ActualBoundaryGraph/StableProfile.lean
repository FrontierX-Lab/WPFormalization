import Papers.WP.Proof.Coefficients.V5ActualBoundaryGraph.StableFamily
import Papers.WP.Proof.Coefficients.V5SourceFactorial.FixedGraph
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.LengthBox

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.ActualBoundaryGraph
open Set WP.External WP.V5.Stage1.StableGenusGamma WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.GraphCoefficient
open WP.V5.Stage1.SourceFactorial
open scoped BigOperators

/-- The exact source physical/polynomial factors; no bound or error data. -/
def patternScale (h₀ k σ u v w c g : ℕ) (x : ℝ) : ℝ :=
  (Z (inverseY x))^(2*(h₀ : ℤ)+(k : ℤ)-2*(c : ℤ)+1-(u : ℤ)) *
    Real.rpow (r (inverseY x)) (((k : ℝ)-2*(σ : ℝ)-(u : ℝ)-2*(v : ℝ)-1)/2) *
      (g : ℝ)^(2*(c : ℤ)-2*(h₀ : ℤ)-(k : ℤ)+(u : ℤ)-(w : ℤ))

lemma patternScale_pos (h₀ k σ u v w c g : ℕ) (hg : 1 ≤ g)
    (x : ℝ) (hx : x ∈ Ico (0 : ℝ) xCritical) : 0 < patternScale h₀ k σ u v w c g x := by
  unfold patternScale
  exact mul_pos (mul_pos (zpow_pos (Analysis.marked_Z_pos _ (inverseY_branch x hx).1) _)
    (Real.rpow_pos_of_pos (r_pos _ (inverseY_branch x hx).1) _))
      (zpow_pos (by exact_mod_cast (show 0 < g by omega)) _)

lemma stable_numeric_nonnegative (P : PsiTheory) (w N : ℕ) (p : Fin w → ℕ)
    (hp : ∀ i, 1 ≤ p i) (x : ℝ) (hx : x ∈ Ico (0 : ℝ) xCritical) :
    0 ≤ stableGenusValue P w N p x := by
  apply Finset.sum_nonneg
  intro a ha
  apply Finset.prod_nonneg
  intro i _
  exact (markedF_positive_cusp_weight P (a i) (p i) (hp i)
    (((mem_stableGenusAllocations w N p a).mp ha).2 i) x hx).le

/-- The fixed source graph profile on actual same-G bounded-boundary volume
series, uniformly over the full prescribed box and every subcritical x. -/
theorem stable_boundary_fixed_graph_profile (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (h₀ k σ u₀ v₀ w c : ℕ) (p : Fin w → ℕ)
    (hc : c = 1 ∨ c = 2) (hw : 1 ≤ w) (hp : ∀ i, 1 ≤ p i)
    (hslots : (∑ i, p i) + u₀ + 2*v₀ + 2*σ = k)
    (hconnected : u₀+v₀+w+c ≤ k-σ+1) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ g : ℕ,
      2*fixedGraphGenusDeficit h₀ k σ (u₀+v₀+w) c + 3*w + 2 ≤ g →
      ∀ L : ∀ i, Fin (p i) → ℝ, (∀ i t, L i t ∈ Icc (0 : ℝ) L₀) →
      ∀ x ∈ Ico (0 : ℝ) xCritical,
      0 ≤ stableBoundaryValue P G w (g-fixedGraphGenusDeficit h₀ k σ (u₀+v₀+w) c) p L x /
          markedF P g 1 x ∧
      stableBoundaryValue P G w (g-fixedGraphGenusDeficit h₀ k σ (u₀+v₀+w) c) p L x /
          markedF P g 1 x ≤ B * patternScale h₀ k σ u₀ v₀ w c g x := by
  have _ := hL₀
  obtain ⟨B,hB,hbound⟩ := fixed_graph_stable_profile P h₀ k σ u₀ v₀ w c p hc hw hp hslots hconnected
  let E := Real.exp ((((∑ i, p i : ℕ) : ℝ)*L₀)/2)
  refine ⟨E*B,mul_pos (Real.exp_pos _) hB,?_⟩
  intro g hg L hL x hx
  let N := g-fixedGraphGenusDeficit h₀ k σ (u₀+v₀+w) c
  have hg1 : 1 ≤ g := by omega
  have hs : Stable g 1 := by unfold Stable;omega
  have hparent := markedF_positive_cusp_weight P g 1 le_rfl hs x hx
  have hvalue := stable_boundary_value_sandwich P G w N p hp L (fun i t => (hL i t).1) x hx
  have hnumeric := stable_numeric_nonnegative P w N p hp x hx
  have hbudget := graph_budget_length_box p L L₀ (fun i t => (hL i t).2)
  have hupper : stableBoundaryValue P G w N p L x ≤ E * stableGenusValue P w N p x :=
    hvalue.2.2.trans (mul_le_mul_of_nonneg_right hbudget hnumeric)
  have hsource : stableGenusValue P w N p x / markedF P g 1 x ≤
      B * patternScale h₀ k σ u₀ v₀ w c g x := by
    simpa only [patternScale,mul_assoc] using hbound g hg x hx
  refine ⟨div_nonneg hvalue.1 hparent.le,?_⟩
  calc
    _ ≤ E * (stableGenusValue P w N p x / markedF P g 1 x) := by
      simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hupper hparent.le
    _ ≤ E * (B * patternScale h₀ k σ u₀ v₀ w c g x) :=
      mul_le_mul_of_nonneg_left hsource (Real.exp_pos _).le
    _ = _ := by ring

end WP.V5.Stage1.ActualBoundaryGraph
