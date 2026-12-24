import Papers.WP.Proof.Combinatorics.CarrierBox.Component
import Papers.WP.Proof.Combinatorics.V5GraphLabels.PhysicalTerms

set_option autoImplicit false
noncomputable section
universe u v
namespace WP.V5.Stage1.CarrierBox
open Set WP.External WP.Task2.CoefficientsWindows WP.V5.Stage1.GraphLabels
open scoped BigOperators

/-- An explicit fixed-type box constant, not a supplied supremum bound. -/
def carrierBoxConstant (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {c : ℕ} (h a k : Fin c → ℕ) (L0 : ℝ) : ℝ :=
  ∏ i, (Real.exp (((a i+k i : ℕ) : ℝ)*L0/2)*cuspVolume G (h i) (a i+k i)) /
    (2*Real.pi^2)^(dimension (h i) (a i+k i))

theorem extended_lengths_mem_box {p : ℕ} (n : ℕ) (L : Fin p → ℝ)
    (L0 : ℝ) (hL0 : 0 ≤ L0) (hL : ∀ i, L i ∈ Icc (0 : ℝ) L0) :
    ∀ i, extendBoundaryLengths n L i ∈ Icc (0 : ℝ) L0 := by
  intro i
  unfold extendBoundaryLengths
  split_ifs with hi
  · exact hL ⟨i.val,hi⟩
  · exact ⟨le_refl 0,hL0⟩

theorem carrierBoxConstant_nonneg (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {c : ℕ} (h a k : Fin c → ℕ) (L0 : ℝ) :
    0 ≤ carrierBoxConstant P G h a k L0 := by
  unfold carrierBoxConstant cuspVolume wpVolume
  positivity

/-- All fixed carrier factors on the complete physical box, including closed
carriers and empty products. No volume-ratio positivity is needed when a+k=0. -/
theorem normalized_carrier_box_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {c : ℕ} (h a k : Fin c → ℕ) (hs : ∀ i, Stable (h i) (a i+k i))
    (L0 : ℝ) (hL0 : 0 ≤ L0) (R : ∀ i, Fin (k i) → ℝ)
    (hR : ∀ i t, R i t ∈ Icc (0 : ℝ) L0) :
    0 ≤ normalizedCarrierVolumeProduct P G h a k R ∧
      normalizedCarrierVolumeProduct P G h a k R ≤ carrierBoxConstant P G h a k L0 := by
  have hb (i : Fin c) := actual_volume_box_upper P G (h i) (a i+k i) (hs i) L0
    (extendBoundaryLengths (a i+k i) (R i))
    (extended_lengths_mem_box _ _ L0 hL0 (hR i))
  unfold normalizedCarrierVolumeProduct carrierBoxConstant
  refine ⟨Finset.prod_nonneg (fun i _ => div_nonneg (hb i).1 (by positivity)),?_⟩
  exact Finset.prod_le_prod₀ (fun i _ => div_nonneg (hb i).1 (by positivity))
    (fun i _ => div_le_div_of_nonneg_right (hb i).2 (by positivity))

/-- Source fixed distinguished-volume factors admit a genuine positive
constant uniform over the original complete boundary box. -/
theorem normalized_carrier_box_uniform (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {c : ℕ} (h a k : Fin c → ℕ) (hs : ∀ i, Stable (h i) (a i+k i))
    (L0 : ℝ) (hL0 : 0 ≤ L0) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ∀ i, Fin (k i) → ℝ,
      (∀ i t, R i t ∈ Icc (0 : ℝ) L0) →
      0 ≤ normalizedCarrierVolumeProduct P G h a k R ∧
        normalizedCarrierVolumeProduct P G h a k R ≤ C := by
  refine ⟨carrierBoxConstant P G h a k L0+1,
    by linarith [carrierBoxConstant_nonneg P G h a k L0],?_⟩
  intro R hR
  have hb := normalized_carrier_box_bound P G h a k hs L0 hL0 R hR
  exact ⟨hb.1,le_trans hb.2 (by linarith)⟩

end WP.V5.Stage1.CarrierBox
