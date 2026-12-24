import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenEndIndex
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalPhysicalGreenPartitionModelSum
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalCyclicGreenConjugacy

/-! Pinching preserves the same three marked slots and the exact
physical cutoff diagonal on the original complete cusp models. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open scoped MatrixGroups UpperHalfPlane NNReal BigOperators

namespace WP.V5.Spectral.SchulzeExact

local instance : DiscreteTopology (sourceGroup 0) := literalNormalSourceFamily.discrete 0
local instance : IsCancelSMul (sourceGroup 0) ℍ := literalNormalSourceFamily.free 0

/-- These are the original smoothly marked generators and the original
newly formed cusp, in the common three actual end positions. -/
def actualZeroGreenMarkedDiagonal (χ : Fin 3 → OrbitSurface (sourceGroup 0) → ℝ)
    (r w : ℝ) (j : Fin 3) (x : ℍ) : ℂ :=
  let γ := (originalEndpointCuspPrimitive j).val
  originalLocalizedCyclicGreenDiagonal γ
    (originalInitialGreenDifferenceProfile r w (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)))
    (actualGreenEndCutoffLift (displacementRegion γ (1 / 4)) (χ j)) x

set_option maxHeartbeats 1450000 in
-- The same original marked periods compute the later resolvent and this initial kernel.
/-- The zero-waist geometric initial trace is read in the same original
marked indices used by the positive source. -/
theorem actual_zero_green_initial_readout_marked
    [Fintype (ParabolicCuspClass (sourceGroup 0))] (r w : ℝ) (hr : 1 < r) (hw : 1 < w)
    (e m ε : ℝ) (he : 0 < e) (hem : e < m) (hm : m < 1 / 4) (hε : 0 < ε) (hεQ : ε ≤ 1 / 4)
    (θ : OrbitSurface (sourceGroup 0) → ℝ)
    (χQ : ParabolicCuspClass (sourceGroup 0) → OrbitSurface (sourceGroup 0) → ℝ)
    (hθ : Continuous θ) (hθK : HasCompactSupport θ) (hχ : ∀ j, Continuous (χQ j))
    (hSupp : ∀ j, tsupport (χQ j) ⊆ cuspClassRegionAt (sourceGroup 0) (1 / 4) j)
    (hOne : ∀ j q, q ∈ cuspClassRegionAt (sourceGroup 0) ε j → χQ j q = 1)
    (hSq : ∀ q, θ q ^ 2 + ∑ j, χQ j q ^ 2 = 1)
    (hMark : let j₀ := actualZeroGreenEndIndex (Fin.last 2)
      ∀ x ∈ displacementRegion (cuspClassPrimitive (sourceGroup 0) j₀).val (1 / 4),
        χQ j₀ (OrbitSurface.projection (sourceGroup 0) x) =
          physicalEndExteriorCutoff (-(1 / 32)) (-(1 / 64))
            (-1 / ((classUnitFrame (sourceGroup 0) j₀)⁻¹ • x).im))
    (hOrd : let j₀ := actualZeroGreenEndIndex (Fin.last 2)
      ∀ j ≠ j₀, ∀ x ∈ displacementRegion (cuspClassPrimitive (sourceGroup 0) j).val (1 / 4),
        χQ j (OrbitSurface.projection (sourceGroup 0) x) =
          physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e)
            ((classUnitFrame (sourceGroup 0) j)⁻¹ • x).im) :
    ∃ comp : Fin 3 → ℝ,
      OriginalPhysicalGreenInitialTraceReadout literalNormalSourceFamily 0 r w
        (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)) θ
        (actualZeroGreenMarkedDiagonal (χQ ∘ actualZeroGreenEndIndex) r w) comp ∧
      let B := (uniformHeight e)⁻¹
      let W := signedAreaGreenComplementWeight (-(1 / 32)) (-(1 / 64))
      let Z := unitCuspGreenComplementWeight (uniformHeight m) (uniformHeight e)
      (∑ j, comp j) = (physicalTotalCyclicGreenTail 0 (1 / 64) B W Z (r : ℂ) -
        physicalTotalCyclicGreenTail 0 (1 / 64) B W Z (w : ℂ)).re := by
  classical
  let Γ := sourceGroup 0
  let E := actualZeroGreenEndIndex
  let c := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
  let P := originalInitialGreenDifferenceProfile r w c
  choose g hLabel hForm hRegion using fun j : ParabolicCuspClass Γ =>
    exists_class_green_unit_primitive j
  have hFcard : Fintype.card (ParabolicCuspClass Γ) = 3 :=
    Nat.card_eq_fintype_card.symm.trans original_zero_cusp_card
  have hMod := original_zero_physical_green_partition_model_sum literalNormalSourceFamily
    hFcard r w hr hw (E (Fin.last 2)) e m ε he hem hm hε hεQ θ χQ hθ hθK hχ hSupp hOne hSq
    hMark hOrd g hLabel hForm hRegion
  let U (j : ParabolicCuspClass Γ) := displacementRegion (g j).val (1 / 4)
  let Dg (j : ParabolicCuspClass Γ) (x : ℍ) :=
    originalLocalizedCyclicGreenDiagonal (g j).val P (actualGreenEndCutoffLift (U j) (χQ j)) x
  let D (j : ParabolicCuspClass Γ) :=
    (fun x : ℍ => classUnitFrame Γ j • x) '' {x : ℍ | x.re ∈ Ico 0 1}
  let comp (j : ParabolicCuspClass Γ) := ∫ x in D j,
    (1 - actualGreenEndCutoffLift (U j) (χQ j) x ^ 2) *
      originalInitialCyclicModelRow (g j).val r w x
  have hSame : actualZeroGreenMarkedDiagonal (χQ ∘ E) r w = Dg ∘ E := by
    funext j x
    let α := originalEndpointCuspPrimitive j
    have hSameClass : (Quotient.mk (parabolicCuspSetoid Γ) α : ParabolicCuspClass Γ) =
        Quotient.mk (parabolicCuspSetoid Γ) (g (E j)) := (hLabel (E j)).symm
    exact original_localized_cyclic_green_diagonal_cusp_class α (g (E j)) hSameClass
      (1/4) le_rfl (χQ (E j)) r w hr hw c
      (continuousOn_original_initial_green_abel_profile r w hr hw) x
  refine ⟨comp ∘ E,?_,?_⟩
  · rw [hSame]
    exact (original_physical_green_initial_trace_reindex literalNormalSourceFamily 0 r w c
      E θ Dg comp).mpr hMod.1
  · simp only [Function.comp_apply,E.sum_comp]
    exact hMod.2

end WP.V5.Spectral.SchulzeExact
