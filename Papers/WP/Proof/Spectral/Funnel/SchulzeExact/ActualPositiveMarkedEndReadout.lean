import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenEndIndex
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalPhysicalGreenPartitionModelSum
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalCyclicGreenConjugacy

/-! The canonical positive model calculation has the same pointwise
cutout diagonal on the original smoothly marked primitives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open WP.Geometry.HyperbolicModel Axial Classification CyclicCoordinates
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.PrimitiveBlocks WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open scoped MatrixGroups UpperHalfPlane NNReal BigOperators

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) :=
  literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

/-- The fixed original generators, with the marked waist in the last slot. -/
def actualPositiveGreenEndGenerator (s : ℝ≥0) (j : Fin 3) : sourceGroup s :=
  Fin.lastCases (originalWordEquiv s (markedUnitBlock true))
    (fun i => (originalOrdinaryCuspPrimitive s i).val) j

/-- Each unchanged cusp uses its own original quarter displacement
chart, while the marked slot uses the chosen attached standard region. -/
def actualPositiveGreenEndRegion (s : ℝ≥0) (V : Set ℍ) (j : Fin 3) : Set ℍ :=
  Fin.lastCases V (fun i => displacementRegion (originalOrdinaryCuspPrimitive s i).val (1/4)) j

/-- The exact subtracted model diagonal with the smoothly marked
primitive on each actual end. -/
def actualPositiveGreenMarkedDiagonal
    (s : ℝ≥0) (V : Set ℍ) (χ : Fin 3 → OrbitSurface (sourceGroup s) → ℝ)
    (r w : ℝ) (j : Fin 3) (x : ℍ) : ℂ :=
  originalLocalizedCyclicGreenDiagonal (actualPositiveGreenEndGenerator s j)
    (originalInitialGreenDifferenceProfile r w (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)))
    (actualGreenEndCutoffLift (actualPositiveGreenEndRegion s V j) (χ j)) x

set_option maxHeartbeats 1750000 in
-- Class-selected generators and the original marking agree after exact cyclic conjugacy.
/-- The original positive Green trace and complete model compensation
are read using the same three smoothly marked cutouts as the resolvent. -/
theorem actual_positive_green_initial_readout_marked
    (s : ℝ≥0) (hs : s ≠ 0) [Fintype (ParabolicCuspClass (sourceGroup s))]
    (hCard : Nat.card (ParabolicCuspClass (sourceGroup s)) = 2)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w)
    (hγ : 2 < |Matrix.trace ((originalWordEquiv s (markedUnitBlock true) : sourceGroup s) :
      SL(2, ℝ)).val|)
    (hPrim : ∀ g : sourceGroup s, ∀ k : ℕ,
      2 ≤ k → g ^ k ≠ originalWordEquiv s (markedUnitBlock true))
    (hLen : translationLength ((originalWordEquiv s (markedUnitBlock true) : sourceGroup s) :
      SL(2, ℝ)) = (s : ℝ))
    (V : Set ℍ) (hV : IsOpen V)
    (hSat : ∀ h : Subgroup.zpowers (originalWordEquiv s (markedUnitBlock true)),
      ∀ x, h • x ∈ V ↔ x ∈ V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection (sourceGroup s) x =
      OrbitSurface.projection (sourceGroup s) y →
      ∃ h : Subgroup.zpowers (originalWordEquiv s (markedUnitBlock true)), h • x = y)
    (e m A B : ℝ) (he : 0 < e) (hem : e < m) (hm : m < 1 / 4) (hB : 0 < B) (hBA : B < A)
    (θ : OrbitSurface (sourceGroup s) → ℝ)
    (χQ : Option (ParabolicCuspClass (sourceGroup s)) → OrbitSurface (sourceGroup s) → ℝ)
    (hθ : Continuous θ) (hθK : HasCompactSupport θ) (hχ : ∀ j, Continuous (χQ j))
    (hSupp : ∀ j, tsupport (χQ j) ⊆ j.elim (OrbitSurface.projection (sourceGroup s) '' V)
      (cuspClassRegionAt (sourceGroup s) (1 / 4)))
    (hOne : ∀ j q, q ∈ cuspClassRegionAt (sourceGroup s) e j → χQ (some j) q = 1)
    (hSq : ∀ q, θ q ^ 2 + ∑ j, χQ j q ^ 2 = 1)
    (k : ℝ) (hk : |k| = (s : ℝ))
    (hMark : ∀ x ∈ V, χQ none (OrbitSurface.projection (sourceGroup s) x) =
      physicalEndExteriorCutoff (-A) (-B)
        (k * (coordinates (originalWordEquiv s (markedUnitBlock true)) hγ x).1))
    (hMarkOff : ∀ x ∉ V, k * (coordinates (originalWordEquiv s (markedUnitBlock true)) hγ x).1 ≤ -A)
    (hOrd : ∀ j x, x ∈ displacementRegion (cuspClassPrimitive (sourceGroup s) j).val (1 / 4) →
      χQ (some j) (OrbitSurface.projection (sourceGroup s) x) =
        physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e)
          ((classUnitFrame (sourceGroup s) j)⁻¹ • x).im) :
    ∃ complement : Fin 3 → ℝ,
      OriginalPhysicalGreenInitialTraceReadout literalNormalSourceFamily s r w
        (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)) θ
        (actualPositiveGreenMarkedDiagonal s V (χQ ∘ actualPositiveGreenEndIndex s hCard) r w)
        complement ∧
      let A' := (uniformHeight e)⁻¹
      let W := signedAreaGreenComplementWeight (-A) (-B)
      let Z := unitCuspGreenComplementWeight (uniformHeight m) (uniformHeight e)
      (∑ j, complement j) = (physicalTotalCyclicGreenTail s B A' W Z (r : ℂ) -
        physicalTotalCyclicGreenTail s B A' W Z (w : ℂ)).re := by
  classical
  let Γ := sourceGroup s
  let γ := originalWordEquiv s (markedUnitBlock true)
  let E := actualPositiveGreenEndIndex s hCard
  let c := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
  let P := originalInitialGreenDifferenceProfile r w c
  choose g hLabel hForm hRegion using fun j : ParabolicCuspClass Γ =>
    exists_class_green_unit_primitive j
  have hFcard : Fintype.card (ParabolicCuspClass Γ) = 2 := Nat.card_eq_fintype_card.symm.trans hCard
  have hMod := original_positive_physical_green_partition_model_sum literalNormalSourceFamily s hs
    hFcard r w hr hw γ hγ hPrim hLen V hV hSat hFibre e m he hem hm θ χQ hθ hθK hχ hSupp hOne hSq
    k (hk.trans hLen.symm) (-A) (-B) (neg_lt_neg hBA) (neg_neg_of_pos hB) hMark hMarkOff
    hOrd g hLabel hForm hRegion
  let gen (j : Option (ParabolicCuspClass Γ)) : Γ := j.elim γ (fun i => (g i).val)
  let U (j : Option (ParabolicCuspClass Γ)) :=
    j.elim V (fun i => displacementRegion (g i).val (1 / 4))
  let Dg (j : Option (ParabolicCuspClass Γ)) (x : ℍ) :=
    originalLocalizedCyclicGreenDiagonal (gen j) P (actualGreenEndCutoffLift (U j) (χQ j)) x
  let L := Subgroup.zpowers (γ : SL(2, ℝ))
  let hL : L ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let : DiscreteTopology L := SubgroupLoops.discrete_of_le L Γ hL
  let : IsCancelSMul L ℍ := SubgroupLoops.free_of_le L Γ hL
  let D (j : Option (ParabolicCuspClass Γ)) := j.elim (OrbitSurface.fundamentalDomain L)
    (fun i => (fun x : ℍ => classUnitFrame Γ i • x) '' {x : ℍ | x.re ∈ Ico 0 1})
  let comp (j : Option (ParabolicCuspClass Γ)) := ∫ x in D j,
    (1 - actualGreenEndCutoffLift (U j) (χQ j) x ^ 2) * originalInitialCyclicModelRow (gen j) r w x
  have hSame : actualPositiveGreenMarkedDiagonal s V (χQ ∘ E) r w = Dg ∘ E := by
    funext j x
    refine Fin.lastCases ?_ (fun i => ?_) j
    · have hE : E (Fin.last 2) = none := actualPositiveGreenEndIndex_marked s hCard
      simp only [actualPositiveGreenMarkedDiagonal,actualPositiveGreenEndRegion,
        actualPositiveGreenEndGenerator,Fin.lastCases_last,Function.comp_apply,hE,Dg,gen,U,
        Option.elim_none,P,c,γ]
    · let α := originalOrdinaryCuspPrimitive s i
      let j : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) α
      have hE : E i.castSucc = some j := actualPositiveGreenEndIndex_ordinary s hCard i
      have hSameClass : (Quotient.mk (parabolicCuspSetoid Γ) α : ParabolicCuspClass Γ) =
          Quotient.mk (parabolicCuspSetoid Γ) (g j) := (hLabel j).symm
      have hSameD := original_localized_cyclic_green_diagonal_cusp_class α (g j) hSameClass
        (1/4) le_rfl (χQ (some j)) r w hr hw c
        (continuousOn_original_initial_green_abel_profile r w hr hw) x
      simpa only [actualPositiveGreenMarkedDiagonal,actualPositiveGreenEndRegion,
        actualPositiveGreenEndGenerator,Fin.lastCases_castSucc,Function.comp_apply,hE,Dg,gen,U,
        Option.elim_some,P,c,α] using hSameD
  refine ⟨comp ∘ E,?_,?_⟩
  · rw [hSame]
    exact (original_physical_green_initial_trace_reindex literalNormalSourceFamily s r w c
      E θ Dg comp).mpr hMod.1
  · simp only [Function.comp_apply,E.sum_comp]
    simpa only [neg_neg] using hMod.2

end WP.V5.Spectral.SchulzeExact
