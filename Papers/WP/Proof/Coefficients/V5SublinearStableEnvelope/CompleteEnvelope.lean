import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.AllocationPowerBound
import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.SqrtProduct
import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.UnstableFactors
import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.CarrierVolume

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.SublinearEnvelope
open Set Finset WP.Analysis WP.V5.Stage1.StableEnvelope WP.V5.DenseGeometry
open WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ComplementaryAllocation

lemma source_genus_implies_large (D : ComplementaryAllocation) (R : ℕ)
    (C : ℝ) (hC : 4 ≤ C)
    (hg : C*((D.n : ℝ)+((R+1+D.carrierComplexity.toNat : ℕ) : ℝ)^2) ≤ D.g) :
    D.carrierComplexity.toNat+2 ≤ D.g := by
  have hm0 : (0 : ℝ) ≤ D.carrierComplexity.toNat := by positivity
  have ht : (D.carrierComplexity.toNat : ℝ)+1 ≤
      ((R+1+D.carrierComplexity.toNat : ℕ) : ℝ) := by exact_mod_cast (show
        D.carrierComplexity.toNat+1 ≤ R+1+D.carrierComplexity.toNat by omega)
  have hn0 : (0 : ℝ) ≤ D.n := by positivity
  have hC0 : 0 ≤ C := by linarith
  have hfour : 4*((R+1+D.carrierComplexity.toNat : ℕ) : ℝ)^2 ≤ D.g :=
    (mul_le_mul_of_nonneg_right hC (sq_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left (show ((R+1+D.carrierComplexity.toNat : ℕ) : ℝ)^2 ≤
        (D.n : ℝ)+((R+1+D.carrierComplexity.toNat : ℕ) : ℝ)^2 by linarith) hC0).trans hg)
  have hh : (D.carrierComplexity.toNat : ℝ)+2 ≤ D.g := by nlinarith
  exact_mod_cast hh

/-- Complete source S.10 scalar synthesis. ONE constant is selected before
all genera, marking orders, compact x, patterns and source remainder orders.
The actual normalized carrier volume and unstable factors are retained. -/
theorem sublinear_stable_envelope_complete (P : PsiTheory) (y : ℝ)
    (hy : y ∈ Ico 0 xCritical) :
    ∃ C : ℝ, 4 ≤ C ∧
    (∀ g p : ℕ, Stable g p → ∀ x ∈ Ico (0 : ℝ) xCritical,
      markedF P g p x ≤ C*literalScale g p x) ∧
    (∀ g : ℕ, Stable g 1 → ∀ x ∈ Ico (0 : ℝ) xCritical,
      C⁻¹*literalScale g 1 x ≤ markedF P g 1 x) ∧
    (∀ x ∈ Icc 0 y,
      (C⁻¹ ≤ a (inverseY x) ∧ a (inverseY x) ≤ C) ∧
      (C⁻¹ ≤ sourceRho x ∧ sourceRho x ≤ C) ∧
      (C⁻¹ ≤ A (inverseY x) ∧ A (inverseY x) ≤ C) ∧
      (C⁻¹ ≤ sourceAction x ∧ sourceAction x ≤ C)) ∧
    (∀ D : ComplementaryAllocation,
      (∑ i ∈ D.stableVertices, (complexity (D.genus i) (D.degree i) : ℤ)) = D.H) ∧
    (∀ (D : ComplementaryAllocation) (x : ℝ), x ∈ Icc 0 y →
      (∏ i ∈ D.stableVertices, scalePower (D.genus i) (D.degree i) x)/scalePower D.g 1 x =
        Real.rpow 4 ((D.g : ℝ)-(∑ i ∈ D.stableVertices, (D.genus i : ℝ))) *
        Real.rpow (sourceAction x) ((complexity D.g 1 : ℝ)-
          (∑ i ∈ D.stableVertices, (complexity (D.genus i) (D.degree i) : ℝ))) *
        Real.rpow (sourceRho x) (((∑ i ∈ D.stableVertices, (D.degree i : ℝ))-1)/2)) ∧
    (∀ D : ComplementaryAllocation, 1 ≤ D.g → ∀ x ∈ Icc 0 y,
      (∏ i ∈ D.stableVertices, scalePower (D.genus i) (D.degree i) x)/scalePower D.g 1 x ≤
        C^(3*(D.carrierComplexity.toNat+D.blocks))) ∧
    (∀ (D : ComplementaryAllocation) (R : ℕ),
      C*((D.n : ℝ)+((R+1+D.carrierComplexity.toNat : ℕ) : ℝ)^2) ≤ D.g →
      Real.sqrt (2*(D.g : ℝ)-1)/
        (∏ i ∈ D.stableVertices, Real.sqrt (complexity (D.genus i) (D.degree i) : ℝ)) ≤
          C*Real.sqrt (D.stableVertices.card : ℝ)) ∧
    (∀ x ∈ Icc 0 y, ∀ u v : ℕ,
      markedF P 0 1 x^u*markedF P 0 2 x^v ≤ C^(u+v)*x^(2*u+v)) ∧
    (∀ g p : ℕ, Stable g p →
      volumeModel P g p/physicalP^(dimension g p) ≤
        C^(complexity g p+1)*((complexity g p-1).factorial : ℝ)) := by
  obtain ⟨U,hU,hupper⟩ := literal_stable_envelope P
  obtain ⟨c,hc,hlower⟩ := literal_parent_lower P
  obtain ⟨B,hB,hcompact⟩ := compact_scalar_bounds y hy
  obtain ⟨V,hV,hvolume⟩ := normalized_volume_factorial_bound P
  obtain ⟨K,hK,hunstable⟩ := unstable_product_bound P y hy
  let C := 4+U+c⁻¹+B+V+K
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  have hC : 4 ≤ C := by dsimp only [C];linarith
  have hCp : 0 < C := by linarith
  have hUC : U ≤ C := by dsimp only [C];linarith
  have hcC : c⁻¹ ≤ C := by dsimp only [C];linarith
  have hBC : B ≤ C := by dsimp only [C];linarith
  have hVC : V ≤ C := by dsimp only [C];linarith
  have hKC : K ≤ C := by dsimp only [C];linarith
  have hactual (x : ℝ) (hx : x ∈ Icc 0 y) := hcompact x hx
  have hcb : ∀ x ∈ Icc 0 y,
      (C⁻¹ ≤ a (inverseY x) ∧ a (inverseY x) ≤ C) ∧
      (C⁻¹ ≤ sourceRho x ∧ sourceRho x ≤ C) ∧
      (C⁻¹ ≤ A (inverseY x) ∧ A (inverseY x) ≤ C) ∧
      (C⁻¹ ≤ sourceAction x ∧ sourceAction x ≤ C) := by
    intro x hx
    exact ⟨positive_bounds_mono hB hBC (hactual x hx).1,
      positive_bounds_mono hB hBC (hactual x hx).2.1,
      positive_bounds_mono hB hBC (hactual x hx).2.2.1,
      positive_bounds_mono hB hBC (hactual x hx).2.2.2⟩
  have hxx (x : ℝ) (hx : x ∈ Icc 0 y) : x ∈ Ico 0 xCritical := ⟨hx.1,hx.2.trans_lt hy.2⟩
  refine ⟨C,hC,?_,?_,hcb,stable_complexity_sum_eq_H,?_,?_,?_,?_,?_⟩
  · intro g p hs x hx
    exact (hupper g p hs x hx).trans
      (mul_le_mul_of_nonneg_right hUC (literalScale_pos g p hs x hx).le)
  · intro g hs x hx
    exact (mul_le_mul_of_nonneg_right ((inv_le_comm₀ hCp hc).mpr hcC)
      (literalScale_pos g 1 hs x hx).le).trans (hlower g hs x hx)
  · intro D x hx
    exact scalePower_product_quotient D.stableVertices D.genus D.degree D.g x (hxx x hx)
  · intro D hg x hx
    exact allocation_scalePower_bound D hg x (hxx x hx) C hC (hcb x hx).2.2.2 (hcb x hx).2.1
  · intro D R hg
    exact (allocation_sqrt_product_bound D (source_genus_implies_large D R C hC hg)).trans
      (mul_le_mul_of_nonneg_right (show 2 ≤ C by linarith) (Real.sqrt_nonneg _))
  · intro x hx u v
    exact (hunstable x hx u v).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith : 0 ≤ K) hKC _) (pow_nonneg hx.1 _))
  · intro g p hs
    exact (hvolume g p hs).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith : 0 ≤ V) hVC _) (by positivity))

end WP.V5.Stage1.SublinearEnvelope
