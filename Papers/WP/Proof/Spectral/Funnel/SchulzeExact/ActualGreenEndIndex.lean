import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualSourceCuspCatalogue
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalPhysicalGreenPartitionTrace

/-! The first two original ends keep their marking at zero waist. The
third common label is the marked boundary or its original pinched cusp. -/

noncomputable section
set_option autoImplicit false

open Function MeasureTheory Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving
open scoped MatrixGroups UpperHalfPlane NNReal BigOperators

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) :=
  literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

/-- At positive waist the two original cusp labels and the marked
axial end form the three fixed geometric indices. -/
def actualPositiveGreenEndIndex (s : ℝ≥0)
    (hCard : Nat.card (ParabolicCuspClass (sourceGroup s)) = 2) :
    Fin 3 ≃ Option (ParabolicCuspClass (sourceGroup s)) :=
  finSuccEquivLast.trans (Equiv.optionCongr (Equiv.ofBijective _
    (original_ordinary_cusp_labels_bijective s hCard)))

@[simp] theorem actualPositiveGreenEndIndex_ordinary (s : ℝ≥0)
    (hCard : Nat.card (ParabolicCuspClass (sourceGroup s)) = 2) (i : Fin 2) :
    actualPositiveGreenEndIndex s hCard i.castSucc = some
      (Quotient.mk (parabolicCuspSetoid (sourceGroup s)) (originalOrdinaryCuspPrimitive s i)) := by
  rw [actualPositiveGreenEndIndex,Equiv.trans_apply,finSuccEquivLast_castSucc]
  rfl

@[simp] theorem actualPositiveGreenEndIndex_marked (s : ℝ≥0)
    (hCard : Nat.card (ParabolicCuspClass (sourceGroup s)) = 2) :
    actualPositiveGreenEndIndex s hCard (Fin.last 2) = none := by
  rw [actualPositiveGreenEndIndex,Equiv.trans_apply,finSuccEquivLast_last]
  rfl

/-- At zero waist the three fixed end labels are the actual primitive
cusps of the same marked source. -/
def actualZeroGreenEndIndex : Fin 3 ≃ ParabolicCuspClass (sourceGroup 0) :=
  Equiv.ofBijective _ original_zero_cusp_labels_bijective

@[simp] theorem actualZeroGreenEndIndex_ordinary (i : Fin 2) :
    actualZeroGreenEndIndex i.castSucc =
      Quotient.mk (parabolicCuspSetoid (sourceGroup 0)) (originalOrdinaryCuspPrimitive 0 i) := by
  change Quotient.mk _ (originalEndpointCuspPrimitive i.castSucc) = _
  rw [originalEndpointCuspPrimitive,Fin.lastCases_castSucc]

@[simp] theorem actualZeroGreenEndIndex_marked : actualZeroGreenEndIndex (Fin.last 2) =
    Quotient.mk (parabolicCuspSetoid (sourceGroup 0)) originalPinchedCuspPrimitive := by
  change Quotient.mk _ (originalEndpointCuspPrimitive (Fin.last 2)) = _
  rw [originalEndpointCuspPrimitive,Fin.lastCases_last]

/-- The literal initial trace is independent of the enumeration of its
actual finite set of ends. In particular it admits the common marking. -/
theorem original_physical_green_initial_trace_reindex
    (F : NormalSourceFamily) (s : ℝ≥0) (r w : ℝ) (c : ℂ)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (core : OrbitSurface (sourceGroup s) → ℝ) (endDiagonal : κ → ℍ → ℂ) (complement : κ → ℝ) :
    OriginalPhysicalGreenInitialTraceReadout F s r w c core (endDiagonal ∘ e) (complement ∘ e) ↔
      OriginalPhysicalGreenInitialTraceReadout F s r w c core endDiagonal complement := by
  have hDiag (z : ℍ) : (∑ j, (endDiagonal ∘ e) j z) = ∑ j, endDiagonal j z :=
    e.sum_comp (fun j => endDiagonal j z)
  have hComp : (∑ j, (complement ∘ e) j) = ∑ j, complement j := e.sum_comp complement
  simp only [OriginalPhysicalGreenInitialTraceReadout,hDiag,hComp]

end WP.V5.Spectral.SchulzeExact
