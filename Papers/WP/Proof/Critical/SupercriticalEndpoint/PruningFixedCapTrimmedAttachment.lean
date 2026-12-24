import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapAttachmentWeight
import Papers.WP.Proof.Geometry.ActualPhysicalHalfCollarArea.ActualTrimmingRadius

/-! Compare the original trimmed cap mask with the physical one-curve
majorant. Both masses use the same rooted native surface area measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set MeasureTheory
open scoped ENNReal Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Spectral WP.V5.Stage1.FermiCollar

universe u v w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (M : HuangBorderedModuliFamily.{u,v,w} G)
  (k : ℕ) (hs : Stable 0 (k+1)) (L : ℝ) (hL : 0 < L)
  (d b : ℝ)
  (X : G.Moduli 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L)))

local notation "Y" => M.realize 0 k 1 hs (fun _ => L) (fun _ => hL) X
local notation "Z" => BorderedGeometry.surface (HuangBorderedSurface.model Y)
local notation "B" => HuangBorderedSurface.model Y
local notation "μ" => QuotientSurface.area Z

private def capAwayFromInheritedCuff (γ : (B).curves.Primitive) : Set (Z).Point :=
  let root := curveParam B ((Y).boundary.curve ((Y).boundaryIndex 0)) 0
  ((B).curves.trace γ)ᶜ \ connectedComponentIn ((B).curves.trace γ)ᶜ root

/-- The physical squared root-deviation weight with a bounded-area mask,
using the actual waist length and collar conductance. -/
def nativeFixedCapMaskedAttachmentWeight (K : Set (Z).Point) : ℝ≥0∞ :=
  ∑ a ∈ Finset.Icc 1 (k-2), ∑ γ ∈ (B).curves.short d,
    let U := capAwayFromInheritedCuff M k hs L hL X γ
    let t := (B).curves.length γ
    if SimpleTrace B γ ∧ (B).curves.trace γ ⊆ intrinsicInterior B ∧
      (μ U).toReal = 2 * Real.pi * ((((k-a : ℕ) : ℝ)) - 1)
    then ENNReal.ofReal (((μ (K ∩ U)).toReal / (μ K).toReal) ^ 2 *
      (conductance t (physicalTrimmingRadius t b))⁻¹)
    else 0

/-- The same original physical mask may be used on both mass terms. If
it retains at least half the full planar cap area, the exact area-based
majorant dominates all its short-curve weights. -/
theorem native_fixed_cap_masked_attachment_le_majorant (hk : 2 ≤ k) (hdb : d < b)
    (K : Set (Z).Point) (hK : Real.pi * ((k : ℝ) - 1) ≤ (μ K).toReal) :
    nativeFixedCapMaskedAttachmentWeight M k hs L hL d b X K ≤
      nativeFixedCapAttachmentMajorant M k hs L hL d X := by
  unfold nativeFixedCapMaskedAttachmentWeight nativeFixedCapAttachmentMajorant
  apply Finset.sum_le_sum
  intro a _
  unfold nativeFixedCapAreaAttachmentSlice
  apply Finset.sum_le_sum
  intro γ hγ
  let U := capAwayFromInheritedCuff M k hs L hL X γ
  let t := (B).curves.length γ
  let l := k-a
  let M₀ := (μ K).toReal
  let W₀ := (μ (K ∩ U)).toReal
  change
    (if SimpleTrace B γ ∧ (B).curves.trace γ ⊆ intrinsicInterior B ∧
        (μ U).toReal = 2 * Real.pi * ((l : ℝ) - 1)
      then ENNReal.ofReal ((W₀ / M₀)^2 * (conductance t (physicalTrimmingRadius t b))⁻¹) else 0)
    ≤
    (if SimpleTrace B γ ∧ (B).curves.trace γ ⊆ intrinsicInterior B ∧
        (μ U).toReal = 2 * Real.pi * ((l : ℝ) - 1)
      then ENNReal.ofReal (nativeFixedCapAttachmentLengthWeight k l t) else 0)
  split_ifs with hSelect
  · apply ENNReal.ofReal_le_ofReal
    have ht : 0 < t := ((B).curves.representative γ).period_pos
    have htd : t ≤ d := ((B).curves.mem_short d γ).mp hγ
    have htb : t < b := htd.trans_lt hdb
    have hK₁ : 0 < (k : ℝ)-1 := by
      have h₂ : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hHalf : 0 < Real.pi * ((k : ℝ)-1) := mul_pos Real.pi_pos hK₁
    have hM : 0 < M₀ := hHalf.trans_le hK
    have hW : 0 ≤ W₀ := ENNReal.toReal_nonneg
    have hFin : μ U ≠ ⊤ := ne_top_of_le_ne_top (Z).finite_area (measure_mono (subset_univ U))
    have hW₁ : W₀ ≤ 2 * Real.pi * ((l : ℝ)-1) :=
      (ENNReal.toReal_mono hFin (measure_mono inter_subset_right)).trans_eq hSelect.2.2
    have hRatio : W₀ / M₀ ≤ 2 * ((l : ℝ)-1) / ((k : ℝ)-1) := by
      calc
        _ ≤ W₀ / (Real.pi * ((k : ℝ)-1)) := div_le_div_of_nonneg_left hW hHalf hK
        _ ≤ 2 * Real.pi * ((l : ℝ)-1) / (Real.pi * ((k : ℝ)-1)) :=
          div_le_div_of_nonneg_right hW₁ hHalf.le
        _ = _ := by field_simp [Real.pi_ne_zero,hK₁.ne']
    let R := physicalTrimmingRadius t b
    have hR : 0 < fullResistance R :=
      fullResistance_pos R (physicalTrimmingRadius_pos t b ht htb)
    have hCond : (conductance t R)⁻¹ ≤ Real.pi / t := by
      rw [conductance,inv_div,fullResistance_at_physical_trimming t b ht htb.le]
      have hArc := Real.arctan_lt_pi_div_two (Real.sqrt (b^2 - t^2) / t)
      exact div_le_div_of_nonneg_right (by linarith) ht.le
    have hPosCond : 0 ≤ (conductance t R)⁻¹ := inv_nonneg.mpr (div_nonneg ht.le hR.le)
    exact mul_le_mul (pow_le_pow_left₀ (div_nonneg hW hM.le) hRatio 2)
      hCond hPosCond (sq_nonneg _)
  · exact le_rfl

/-- The original one-cuff native model has exactly its planar Gauss–Bonnet
area. This makes the untrimmed comparison a direct specialization. -/
theorem native_fixed_cap_total_area_toReal :
    (μ univ).toReal = 2 * Real.pi * ((k : ℝ) - 1) := by
  have hB : (B).boundaries = 1 := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (Y).boundaryIndex).symm
  have hEuler := (B).euler_eq
  rw [(Y).genus_eq,(Y).cusps_eq,hB] at hEuler
  have hNeg : ((B).negativeEuler : ℝ) + 2 = (k : ℝ) + 1 := by
    exact_mod_cast (show (B).negativeEuler + 2 = k + 1 from by simpa using hEuler)
  rw [(B).gauss_bonnet,ENNReal.toReal_ofReal (by positivity)]
  congr 1
  linarith

end WP.V5.Stage1.PruningAttachment
