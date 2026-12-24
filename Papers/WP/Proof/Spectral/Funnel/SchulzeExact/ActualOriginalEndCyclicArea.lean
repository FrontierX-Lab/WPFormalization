import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicAreaData
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPositiveMarkedEndReadout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPositiveMarkedWallSide
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralOrdinaryMeasuredGreen

/-! The three original generators have a common fixed-period measure
space, with the positive half-period on the parabolic slots. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.PrimitiveBlocks
open WP.V5.Stage1.FermiCollar Axial AxisClassification

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

/-- The literal cyclic subgroup of one of the three original ends. -/
def actualOriginalEndModel (s : ℝ≥0) (j : Fin 3) : Subgroup SL(2, ℝ) :=
  Subgroup.zpowers (actualPositiveGreenEndGenerator s j : SL(2, ℝ))

/-- Inclusion into the actual moving original deck group. -/
theorem actual_original_end_model_le (s : ℝ≥0) (j : Fin 3) :
    actualOriginalEndModel s j ≤ sourceGroup s :=
  Subgroup.zpowers_le.mpr (actualPositiveGreenEndGenerator s j).property

instance actualOriginalEndModel_discrete (s : ℝ≥0) (j : Fin 3) : DiscreteTopology (actualOriginalEndModel s j) :=
  SubgroupLoops.discrete_of_le _ _ (actual_original_end_model_le s j)
instance actualOriginalEndModel_free (s : ℝ≥0) (j : Fin 3) : IsCancelSMul (actualOriginalEndModel s j) ℍ :=
  SubgroupLoops.free_of_le _ _ (actual_original_end_model_le s j)

/-- The original physical parameterization in each marked width-one or
positive signed-area frame. -/
def actualOriginalEndPoint (s : ℝ≥0) (j : Fin 3) (x : ℝ × ℝ) : ℍ :=
  Fin.lastCases (literalMarkedMeasuredPoint s) (literalOrdinaryMeasuredPoint s) j x

/-- Its active radial line in the common fixed signed coordinate. -/
def actualOriginalEndActive (s : ℝ≥0) (j : Fin 3) : Set ℝ :=
  Fin.lastCases (if s = 0 then Ioi 0 else univ) (fun _ => Ioi 0) j

/-- The original marked-word and the stabilized period come from the
same element of the original group. -/
theorem actual_original_marked_end_matrix (s : ℝ≥0) :
    (actualPositiveGreenEndGenerator s (Fin.last 2) : SL(2, ℝ)) =
      literalPinchingMarkedWord (s : ℝ) := by
  simpa only [actualPositiveGreenEndGenerator,Fin.lastCases_last] using
    original_marked_pinching_word_readout s

private theorem actual_original_marked_end_model (s : ℝ≥0) :
    actualOriginalEndModel s (Fin.last 2) = Subgroup.zpowers (literalPinchingMarkedWord (s : ℝ)) :=
  congrArg Subgroup.zpowers (actual_original_marked_end_matrix s)

private theorem actual_original_ordinary_end_model (s : ℝ≥0) (i : Fin 2) :
    actualOriginalEndModel s i.castSucc = Subgroup.zpowers ((originalOrdinaryCuspPrimitive s i).val : SL(2, ℝ)) := by
  simp only [actualOriginalEndModel,actualPositiveGreenEndGenerator,Fin.lastCases_castSucc]

private theorem actual_cyclic_area_change_group {H H' : Subgroup SL(2, ℝ)}
    [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology H'] [IsCancelSMul H' ℍ]
    {p : ℝ × ℝ → ℍ} {U : Set ℝ} (hH : H = H')
    (h : Nonempty (ActualCyclicAreaData H p U)) :
    Nonempty (ActualCyclicAreaData H' p U) := by
  subst H'
  exact h

/-- Each complete model has a genuine measure-preserving period and
retained compact band at the exact same original primitive. -/
theorem exists_actual_original_end_cyclic_area (s : ℝ≥0) (j : Fin 3) :
    Nonempty (ActualCyclicAreaData (actualOriginalEndModel s j) (actualOriginalEndPoint s j)
      (actualOriginalEndActive s j)) := by
  induction j using Fin.lastCases with
  | cast i =>
    let H := Subgroup.zpowers ((originalOrdinaryCuspPrimitive s i).val : SL(2, ℝ))
    have hEq : actualOriginalEndModel s i.castSucc = H := actual_original_ordinary_end_model s i
    let : DiscreteTopology H := hEq ▸ actualOriginalEndModel_discrete s i.castSucc
    let : IsCancelSMul H ℍ := hEq ▸ actualOriginalEndModel_free s i.castSucc
    have h := exists_actual_width_one_cyclic_area_data (originalOrdinaryCuspPrimitive s i).val
      (originalOrdinaryCuspFrame s i) (Or.inl (original_ordinary_cusp_frame_period_one s i))
    have hP : actualOriginalEndPoint s i.castSucc = literalOrdinaryMeasuredPoint s i := by
      funext x
      simp only [actualOriginalEndPoint,Fin.lastCases_castSucc]
    rw [hP,actualOriginalEndActive,Fin.lastCases_castSucc]
    exact actual_cyclic_area_change_group hEq.symm h
  | last =>
    let H := Subgroup.zpowers (literalPinchingMarkedWord (s : ℝ))
    have hEq : actualOriginalEndModel s (Fin.last 2) = H := actual_original_marked_end_model s
    let : DiscreteTopology H := hEq ▸ actualOriginalEndModel_discrete s (Fin.last 2)
    let : IsCancelSMul H ℍ := hEq ▸ actualOriginalEndModel_free s (Fin.last 2)
    have hP : actualOriginalEndPoint s (Fin.last 2) = literalMarkedMeasuredPoint s := by
      funext x
      simp only [actualOriginalEndPoint,Fin.lastCases_last]
    rw [hP,actualOriginalEndActive,Fin.lastCases_last]
    by_cases hs : s = 0
    · subst s
      let g := literalPinchingMarkedWord 0
      let H' := Subgroup.zpowers g⁻¹
      have hHG : H' = H := Subgroup.zpowers_inv
      let : DiscreteTopology H' := hHG.symm ▸ inferInstanceAs (DiscreteTopology H)
      let : IsCancelSMul H' ℍ := hHG.symm ▸ inferInstanceAs (IsCancelSMul H ℍ)
      have h := exists_actual_width_one_cyclic_area_data g⁻¹ literalPinchingEndpointFrame
        (Or.inr actual_literal_endpoint_marked_inverse_period)
      have hno : ¬ 0 < ((0 : ℝ≥0) : ℝ) := by norm_num
      have hF : literalMarkedMeasuredPoint 0 =
          (fun x : ℝ × ℝ => literalPinchingEndpointFrame • UpperHalfPlane.ofComplex ⟨x.2,x.1⁻¹⟩) := by
        funext x
        simp only [literalMarkedMeasuredPoint,dite_eq_right hno]
      rw [hF,if_pos rfl]
      exact actual_cyclic_area_change_group (hHG.trans hEq.symm) h
    · have hp : 0 < (s : ℝ) := lt_of_le_of_ne s.property (Ne.symm (by exact_mod_cast hs))
      have h := exists_actual_positive_marked_cyclic_area_data (s : ℝ) hp
      have hF : literalMarkedMeasuredPoint s =
          (fun x : ℝ × ℝ => literalPositivePinchingPoint s hp x.1 x.2) := by
        funext x
        simp only [literalMarkedMeasuredPoint,dite_eq_left hp]
      rw [hF,if_neg hs]
      exact actual_cyclic_area_change_group hEq.symm h

end WP.V5.Spectral.SchulzeExact
