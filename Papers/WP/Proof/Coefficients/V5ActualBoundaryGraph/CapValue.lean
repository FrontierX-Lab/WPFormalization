import Papers.WP.Proof.Coefficients.V5ActualBoundaryGraph.StableFamily
import Papers.WP.Proof.Coefficients.V5CapProductTails.ActualCaps

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.ActualBoundaryGraph
open Set WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.CapProductTails
open scoped BigOperators

def capProductSeries (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) : PowerSeries ℝ :=
  ∏ i, boundarySeries P G 0 (p i) (L i)

def capProductValue (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (L : ∀ i, Fin (p i) → ℝ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, PowerSeries.coeff j (capProductSeries P G b p L) * x^j

lemma cap_product_real_majorant (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ∀ i, Fin (p i) → ℝ,
      (∀ i t, L i t ∈ Icc (0 : ℝ) L₀) → ∀ x ∈ Icc (0 : ℝ) xCritical, ∀ j : ℕ,
      0 ≤ PowerSeries.coeff j (capProductSeries P G b p L) * x^j ∧
      PowerSeries.coeff j (capProductSeries P G b p L) * x^j ≤ C * powerTail (-3/2 : ℝ) j := by
  obtain ⟨C,hC,hbound⟩ := mixed_cap_product_tail P G b p hp hp2 L₀ hL₀
  refine ⟨C,hC,?_⟩
  intro L hL x hx j
  have hb := hbound L hL j
  have hcoef : 0 ≤ PowerSeries.coeff j (capProductSeries P G b p L) :=
    nonneg_of_mul_nonneg_left hb.1 (pow_pos Analysis.xCritical_pos_parameter _)
  exact ⟨mul_nonneg hcoef (pow_nonneg hx.1 _),
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 j) hcoef).trans hb.2⟩

lemma cap_product_hasSum (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (L : ∀ i, Fin (p i) → ℝ)
    (hL : ∀ i t, L i t ∈ Icc (0 : ℝ) L₀) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) xCritical) :
    HasSum (fun j : ℕ => PowerSeries.coeff j (capProductSeries P G b p L) * x^j)
      (capProductValue P G b p L x) := by
  obtain ⟨C,_hC,hbound⟩ := cap_product_real_majorant P G b p hp hp2 L₀ hL₀
  apply Summable.hasSum
  apply Summable.of_norm_bounded ((powerTail_summable (-3/2) (by norm_num)).mul_left C)
  intro j
  have hb := hbound L hL x hx j
  simpa only [Real.norm_eq_abs,abs_of_nonneg hb.1] using hb.2

/-- One finite endpoint bound for all actual cap values, on the complete
fixed box and closed real critical interval. -/
theorem cap_product_value_uniform_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ M : ℝ, 0 < M ∧ ∀ L : ∀ i, Fin (p i) → ℝ,
      (∀ i t, L i t ∈ Icc (0 : ℝ) L₀) → ∀ x ∈ Icc (0 : ℝ) xCritical,
      0 ≤ capProductValue P G b p L x ∧ capProductValue P G b p L x ≤ M := by
  obtain ⟨C,hC,hbound⟩ := cap_product_real_majorant P G b p hp hp2 L₀ hL₀
  refine ⟨C * tailMass (-3/2),mul_pos hC (tailMass_pos (-3/2) (by norm_num)),?_⟩
  intro L hL x hx
  have hs := cap_product_hasSum P G b p hp hp2 L₀ hL₀ L hL x hx
  have hmajor := (powerTail_summable (-3/2) (by norm_num)).mul_left C
  refine ⟨by unfold capProductValue;exact tsum_nonneg (fun j => (hbound L hL x hx j).1),?_⟩
  have hu := hs.summable.tsum_le_tsum (fun j => (hbound L hL x hx j).2) hmajor
  simpa only [hs.tsum_eq,tsum_mul_left,tailMass] using hu

end WP.V5.Stage1.ActualBoundaryGraph
