import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningSingleCapVolumes
import Papers.WP.Proof.Marked.ExternalBoundaryPermutation
import Papers.WP.Proof.RandomGeometry.PantsMomentAsymptoticsStarVolume
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangBoundaryObjects

/-! The finite cusp allocation and the actual fixed-positive WP
normalization for one marked cut of the planar cap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set MeasureTheory
open scoped ENNReal Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.RandomGeometry WP.V5.Spectral
open WP.V5.CoefficientsVolume.Continuation

universe u v
variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)

private theorem cap_length_vector_nonnegative (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∀ i, 0 ≤ carrierBoundaryLengths k (fun _ : Fin 1 => L) i := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [carrierBoundaryLengths,Fin.append_left]
  · simpa only [carrierBoundaryLengths,Fin.append_right] using hL

/-- The actual parent volume with the inherited cuff last is exactly
the volume of the same physical length used in the allocation ratio. -/
theorem fixed_cap_parent_volume_eq_active (k : ℕ) (hStable : WP.Stable 0 (k+1))
    (L : ℝ) (hL : 0 ≤ L) :
    wpVolume G 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L)) =
      wpVolume G 0 (k+1) (activeBoundaryLengths (show 1 ≤ k+1 by omega) (fun _ : Fin 1 => L)) := by
  let x : Fin 1 → ℝ := fun _ => L
  let e : Fin (1+k) ≃ Fin (k+1) := finCongr (Nat.add_comm 1 k)
  let A := activeBoundaryLengths (show 1 ≤ k+1 by omega) x
  have hFlip : A ∘ e = activeBoundaryLengths (show 1 ≤ 1+k by omega) x := by
    funext i
    simp only [Function.comp_apply,A,activeBoundaryLengths]
    apply Finset.sum_congr rfl
    intro j _
    have hj : Fin.castLE (show 1 ≤ k+1 by omega) j = e i ↔
        Fin.castLE (show 1 ≤ 1+k by omega) j = i := by simp [Fin.ext_iff,e]
    simp only [hj]
  have hAppend : activeBoundaryLengths (show 1 ≤ 1+k by omega) x =
      Fin.append x (fun _ : Fin k => 0) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact activeBoundaryLengths_apply _ x j
    · rw [Fin.append_right]
      apply activeBoundaryLengths_eq_zero
      simp
  have hCarrier := cap_length_vector_nonnegative k L hL
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G 0 (k+1) _ hStable hCarrier,
    Geometry.wpVolume_eq_boundaryVolumeModel P G 0 (k+1) _ hStable
      (activeBoundaryLengths_nonneg _ x (fun _ => hL)),carrierBoundaryLengths,
    boundaryVolumeModel_zero_prefix_eq_suffix,←hAppend,←hFlip]
  exact boundaryVolumeModel_reindex P 0 (1+k) (k+1) A e

/-- Positivity of the very same original cap's full WP measure follows
from the known positive all-cusp volume and the boundary polynomial. -/
theorem fixed_cap_parent_volume_positive (k : ℕ) (hStable : WP.Stable 0 (k+1))
    (L : ℝ) (hL : 0 ≤ L) :
    0 < wpVolume G 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L)) := by
  let D := carrierBoundaryLengths k (fun _ : Fin 1 => L)
  have hD := cap_length_vector_nonnegative k L hL
  have hCusp : 0 < cuspVolume G 0 (k+1) :=
    WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 _ hStable (by omega)
  have hRatio := (geometric_boundary_majorant_nonempty P G 0 (k+1) hStable (by omega) D hD).1
  exact hCusp.trans_le (by simpa only [one_mul] using (le_div_iff₀ hCusp).mp hRatio)

/-- Reindex the same finite labelled allocations used by the physical
closed cutoff and by the normalized orbit integration. -/
theorem fixed_cap_allocation_sum_eq_powersetCard {A : Type*} [AddCommMonoid A]
    (k l : ℕ) (f : Finset (Fin k) → A) :
    (∑ I : {I : Finset (Fin k) // I.card = l}, f I.val) =
      ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard l, f I := by
  let L := (Finset.univ : Finset (Fin k)).powersetCard l
  let e : {I : Finset (Fin k) // I.card = l} ≃ L := Equiv.subtypeEquivRight
    (fun I => by simp only [L,Finset.mem_powersetCard,Finset.subset_univ,true_and])
  exact (e.sum_comp (fun I : L => f I.val)).trans (Finset.sum_coe_sort L f)

/-- Summing the fixed labelled orbit integrals and dividing by the actual
old cap WP mass produces the printed allocation density. Each test is
on the same original fixed-positive parent, for a specified cusp subset. -/
theorem fixed_cap_normalized_lintegral_of_labelled_orbit_integrals
    (a l : ℕ) (ha : 1 ≤ a) (hl : 2 ≤ l) (L δ : ℝ) (hL : 0 < L)
    (F : ℝ → ℝ≥0∞)
    (W : {I : Finset (Fin (a+l)) // I.card = l} →
      G.Moduli 0 (a+l+1) (carrierBoundaryLengths (a+l) (fun _ : Fin 1 => L)) → ℝ≥0∞)
    (hMeas : ∀ I, Measurable (W I))
    (hOrbit : ∀ I,
      (∫⁻ X, W I X ∂G.wpMeasure 0 (a+l+1) (carrierBoundaryLengths (a+l) (fun _ : Fin 1 => L))) =
        ∫⁻ t in Ioc 0 δ, F t * ENNReal.ofReal (
          wpVolume G 0 (a+2) (activeBoundaryLengths (show 2 ≤ a+2 by omega) ![L,t]) *
          wpVolume G 0 (l+1) (activeBoundaryLengths (show 1 ≤ l+1 by omega) (fun _ : Fin 1 => t)) * t)) :
    let μ := G.wpMeasure 0 (a+l+1) (carrierBoundaryLengths (a+l) (fun _ : Fin 1 => L))
    Measurable (fun X => ∑ I, W I X) ∧
      (∫⁻ X, (∑ I, W I X) ∂(μ univ)⁻¹ • μ) =
        ∫⁻ t in Ioc 0 δ, F t * ENNReal.ofReal (planarCapWPAllocationRatio G a l L t * t) := by
  let k := a+l
  let D := carrierBoundaryLengths k (fun _ : Fin 1 => L)
  let A := activeBoundaryLengths (show 1 ≤ k+1 by omega) (fun _ : Fin 1 => L)
  let μ := G.wpMeasure 0 (k+1) D
  let V := wpVolume G 0 (k+1) A
  let J (t : ℝ) := wpVolume G 0 (a+2) (activeBoundaryLengths (show 2 ≤ a+2 by omega) ![L,t]) *
    wpVolume G 0 (l+1) (activeBoundaryLengths (show 1 ≤ l+1 by omega) (fun _ : Fin 1 => t)) * t
  have hStable : WP.Stable 0 (k+1) := by unfold WP.Stable; dsimp [k]; omega
  have hD := cap_length_vector_nonnegative k L hL.le
  have hμ : μ univ = ENNReal.ofReal V := by
    have hFinite := G.finite_volume 0 (k+1) D hStable hD
    change μ univ = ENNReal.ofReal (wpVolume G 0 (k+1) A)
    rw [←fixed_cap_parent_volume_eq_active G k hStable L hL.le]
    exact (ENNReal.ofReal_toReal hFinite).symm
  have hV : 0 < V := by
    change 0 < wpVolume G 0 (k+1) A
    rw [←fixed_cap_parent_volume_eq_active G k hStable L hL.le]
    exact fixed_cap_parent_volume_positive G k hStable L hL.le
  have hInv : (ENNReal.ofReal V)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hV).ne'
  have hBin : Fintype.card {I : Finset (Fin k) // I.card = l} = k.choose a := by
    rw [Fintype.card_finset_len,Fintype.card_fin, ← Nat.choose_symm (show l ≤ k by dsimp [k]; omega)]
    rw [show k-l = a by dsimp [k]; omega]
  change Measurable (fun X => ∑ I, W I X) ∧
    (∫⁻ X, (∑ I, W I X) ∂(μ univ)⁻¹ • μ) = _
  refine ⟨Finset.measurable_sum _ (fun I _ => hMeas I),?_⟩
  rw [lintegral_smul_measure,smul_eq_mul,hμ,lintegral_finsetSum _ (fun I _ => hMeas I)]
  change (ENNReal.ofReal V)⁻¹ * (∑ I, ∫⁻ X, W I X ∂μ) = _
  simp_rw [show ∀ I, (∫⁻ X, W I X ∂μ) = ∫⁻ t in Ioc 0 δ, F t * ENNReal.ofReal (J t) from hOrbit]
  rw [Finset.sum_const,Finset.card_univ,hBin,nsmul_eq_mul,←mul_assoc,←lintegral_const_mul' _ _
    (ENNReal.mul_ne_top hInv (ENNReal.natCast_ne_top _))]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have hW₁ : 0 ≤ wpVolume G 0 (a+2) (activeBoundaryLengths (show 2 ≤ a+2 by omega) ![L,t]) :=
    ENNReal.toReal_nonneg
  have hW₂ : 0 ≤ wpVolume G 0 (l+1) (activeBoundaryLengths (show 1 ≤ l+1 by omega) (fun _ : Fin 1 => t)) :=
    ENNReal.toReal_nonneg
  have hNumer : 0 ≤ (Nat.choose k a : ℝ) *
      wpVolume G 0 (a+2) (activeBoundaryLengths (show 2 ≤ a+2 by omega) ![L,t]) *
      wpVolume G 0 (l+1) (activeBoundaryLengths (show 1 ≤ l+1 by omega) (fun _ : Fin 1 => t)) := by positivity
  simp only [planarCapWPAllocationRatio]
  rw [ENNReal.ofReal_mul (div_nonneg hNumer hV.le),ENNReal.ofReal_div_of_pos hV,
    ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hW₁),ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast,div_eq_mul_inv]
  simp only [J,ENNReal.ofReal_mul (mul_nonneg hW₁ hW₂),ENNReal.ofReal_mul hW₁]
  ac_rfl

end WP.V5.Stage1.PruningAttachment
