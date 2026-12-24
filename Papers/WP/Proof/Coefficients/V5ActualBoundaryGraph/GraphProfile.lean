import Papers.WP.Proof.Coefficients.V5ActualBoundaryGraph.StableProfile
import Papers.WP.Proof.Coefficients.V5ActualBoundaryGraph.CapDegrees

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.ActualBoundaryGraph
open Set WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.GraphCoefficient
open scoped BigOperators

/-- The complete actual boundary/cap coefficient numerator obeys the source
fixed-pattern profile. All normal WP data are shared, and the literal u/v cap
product and stable genus sum are joined by a proved Cauchy-product identity. -/
theorem actual_graph_value_fixed_profile (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (h₀ k σ u₀ v₀ w c : ℕ) (p : Fin w → ℕ)
    (hc : c = 1 ∨ c = 2) (hw : 1 ≤ w) (hp : ∀ i, 1 ≤ p i)
    (hslots : (∑ i, p i) + u₀ + 2*v₀ + 2*σ = k)
    (hconnected : u₀+v₀+w+c ≤ k-σ+1) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ g : ℕ,
      2*fixedGraphGenusDeficit h₀ k σ (u₀+v₀+w) c + 3*w + 2 ≤ g →
      ∀ (Lc : ∀ i, Fin (capDegrees u₀ v₀ i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ),
      (∀ i t, Lc i t ∈ Icc (0 : ℝ) L₀) → (∀ i t, Ls i t ∈ Icc (0 : ℝ) L₀) →
      ∀ x ∈ Ico (0 : ℝ) xCritical,
      0 ≤ classifiedGraphValue P G (u₀+v₀) w (g-fixedGraphGenusDeficit h₀ k σ (u₀+v₀+w) c)
          (capDegrees u₀ v₀) p Lc Ls x / markedF P g 1 x ∧
      classifiedGraphValue P G (u₀+v₀) w (g-fixedGraphGenusDeficit h₀ k σ (u₀+v₀+w) c)
          (capDegrees u₀ v₀) p Lc Ls x / markedF P g 1 x ≤ B * patternScale h₀ k σ u₀ v₀ w c g x := by
  obtain ⟨B,hB,hstable⟩ := stable_boundary_fixed_graph_profile P G h₀ k σ u₀ v₀ w c p
    hc hw hp hslots hconnected L₀ hL₀
  obtain ⟨M,hM,hcaps⟩ := cap_product_value_uniform_bound P G (u₀+v₀) (capDegrees u₀ v₀)
    (capDegrees_positive u₀ v₀) (capDegrees_le_two u₀ v₀) L₀ hL₀
  refine ⟨M*B,mul_pos hM hB,?_⟩
  intro g hg Lc Ls hLc hLs x hx
  have hcval := hcaps Lc hLc x ⟨hx.1,hx.2.le⟩
  have hsval := hstable g hg Ls hLs x hx
  rw [classified_graph_value_factorization P G (u₀+v₀) w
    (g-fixedGraphGenusDeficit h₀ k σ (u₀+v₀+w) c) (capDegrees u₀ v₀) p
      (capDegrees_positive u₀ v₀) (capDegrees_le_two u₀ v₀) hp L₀ hL₀ Lc Ls hLc
        (fun i t => (hLs i t).1) x hx,mul_div_assoc]
  refine ⟨mul_nonneg hcval.1 hsval.1,?_⟩
  calc
    _ ≤ M * (stableBoundaryValue P G w (g-fixedGraphGenusDeficit h₀ k σ (u₀+v₀+w) c) p Ls x /
        markedF P g 1 x) := mul_le_mul_of_nonneg_right hcval.2 hsval.1
    _ ≤ M * (B * patternScale h₀ k σ u₀ v₀ w c g x) :=
      mul_le_mul_of_nonneg_left hsval.2 hM.le
    _ = _ := by ring

end WP.V5.Stage1.ActualBoundaryGraph
