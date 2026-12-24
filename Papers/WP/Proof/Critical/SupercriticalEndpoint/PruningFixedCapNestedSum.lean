import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapTrimmedAttachment
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Inject the original nested branch weight into the literal complete
fixed-cuff cap sum using its physical curve and cusp allocation. -/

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
  (k : ℕ) (hs : Stable 0 (k+1)) (L : ℝ) (hL : 0 < L) (d b : ℝ)
  (X : G.Moduli 0 (k+1) (carrierBoundaryLengths k (fun _ : Fin 1 => L)))

local notation "Y" => M.realize 0 k 1 hs (fun _ => L) (fun _ => hL) X
local notation "Z" => BorderedGeometry.surface (HuangBorderedSurface.model Y)
local notation "B" => HuangBorderedSurface.model Y
local notation "μ" => QuotientSurface.area Z

private def physicalCapNestedAway (γ : (B).curves.Primitive) : Set (Z).Point :=
  let root := curveParam B ((Y).boundary.curve ((Y).boundaryIndex 0)) 0
  ((B).curves.trace γ)ᶜ \ connectedComponentIn ((B).curves.trace γ)ᶜ root

local notation "away" => physicalCapNestedAway M k hs L hL X

/-- The original nested selection contributes its exact weight to the
same fixed-positive cap's finite short-curve sum. Its index is the
physical curve paired with the number of cusps on the inherited side. -/
theorem original_nested_branch_weight_sum_le_fixed_cap
    {r : ℕ} (J : Finset (Fin r)) (ℓ : Fin r → ℕ)
    (γ : Fin r → (B).curves.Primitive) (hInj : Set.InjOn γ (↑J : Set (Fin r)))
    (K : Set (Z).Point) (mass : ℝ) (W t : Fin r → ℝ)
    (hAllocation : ∀ j ∈ J, 2 ≤ ℓ j ∧ ℓ j < k)
    (hShort : ∀ j ∈ J, γ j ∈ (B).curves.short d)
    (hSimple : ∀ j ∈ J, SimpleTrace B (γ j))
    (hInterior : ∀ j ∈ J, (B).curves.trace (γ j) ⊆ intrinsicInterior B)
    (hArea : ∀ j ∈ J, (μ (away (γ j))).toReal = 2 * Real.pi * ((ℓ j : ℝ) - 1))
    (hTrim : ∀ j ∈ J, W j = (μ (K ∩ away (γ j))).toReal)
    (hMass : mass = (μ K).toReal) (hLength : ∀ j ∈ J, t j = (B).curves.length (γ j)) :
    (∑ j ∈ J, ENNReal.ofReal ((W j / mass)^2 *
      (conductance (t j) (physicalTrimmingRadius (t j) b))⁻¹)) ≤
      nativeFixedCapMaskedAttachmentWeight M k hs L hL d b X K := by
  classical
  let I := Finset.Icc 1 (k-2)
  let S := (B).curves.short d
  let e (j : Fin r) : ℕ × (B).curves.Primitive := (k-ℓ j,γ j)
  let w (c : ℕ × (B).curves.Primitive) : ℝ≥0∞ :=
    let U := away c.2
    let t := (B).curves.length c.2
    if SimpleTrace B c.2 ∧ (B).curves.trace c.2 ⊆ intrinsicInterior B ∧
      (μ U).toReal = 2 * Real.pi * ((((k-c.1 : ℕ) : ℝ)) - 1)
    then ENNReal.ofReal (((μ (K ∩ U)).toReal / (μ K).toReal)^2 *
      (conductance t (physicalTrimmingRadius t b))⁻¹)
    else 0
  have hMaps : J.image e ⊆ I ×ˢ S := by
    intro c hc
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hl,hk⟩ := hAllocation j hj
    refine Finset.mem_product.mpr ⟨?_,hShort j hj⟩
    change k - ℓ j ∈ Finset.Icc 1 (k-2)
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have heq (j : Fin r) (hj : j ∈ J) :
      ENNReal.ofReal ((W j / mass)^2 * (conductance (t j) (physicalTrimmingRadius (t j) b))⁻¹) =
        w (e j) := by
    obtain ⟨hl,hk⟩ := hAllocation j hj
    have hNat : k-(k-ℓ j) = ℓ j := by omega
    have hSelect : SimpleTrace B (γ j) ∧ (B).curves.trace (γ j) ⊆ intrinsicInterior B ∧
        (μ (away (γ j))).toReal = 2 * Real.pi * ((((k-(k-ℓ j) : ℕ) : ℝ)) - 1) := by
      rw [hNat]
      exact ⟨hSimple j hj,hInterior j hj,hArea j hj⟩
    simp only [w,e,ite_eq_left hSelect,hTrim j hj,hMass,hLength j hj]
  calc
    _ = ∑ j ∈ J, w (e j) := Finset.sum_congr rfl heq
    _ = ∑ c ∈ J.image e, w c := (Finset.sum_image
      (fun x hx y hy h => hInj hx hy (congrArg Prod.snd h))).symm
    _ ≤ ∑ c ∈ I ×ˢ S, w c := Finset.sum_le_sum_of_subset_of_nonneg hMaps (fun _ _ _ => zero_le)
    _ = _ := by
      rw [Finset.sum_product]
      rfl

end WP.V5.Stage1.PruningAttachment
