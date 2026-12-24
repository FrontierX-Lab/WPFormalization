import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCurveGeometry
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualJointBorderedSlices

/-! The same canonical original WP geometry supplies its physical
fixed-boundary dictionaries and jointly measurable mixed faces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP (actualZeroSliceIdentification actual_zero_slice_marking_action)

variable {Ψ : PsiTheory} (I : IntersectionRealization.{0} Ψ)
  (h : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
    let D := I.classes g n
    (actualWPModuliMeasure g n L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
        (dimension g n).factorial)

local notation "G" => actualWeilPeterssonGeometryOfCohomologicalComparison I h

set_option maxHeartbeats 850000 in
-- The exact charts at zero and nonzero lengths have dependent original moduli types.
/-- The canonical fixed-boundary dictionary transports its literal
orbifold measure and agrees with the original all-cusped dictionary. -/
def actualCanonicalBorderedTypeSource (g n : ℕ) (st : Stable g n)
    (hPositive : ∀ j, PositiveParabolicPSL ((actualWPPeripheral g n st).generator j : PSL2)) :
    ClassicalBorderedTypeSource (actualCanonicalWPTypeSource I h g n st hPositive) := by
  let P := actualWPPeripheral g n st
  let S := actualCanonicalWPTypeSource I h g n st hPositive
  let L₀ : Fin n → ℝ := fun _ => 0
  let h₀ : ∀ i, 0 ≤ L₀ i := fun _ => le_rfl
  let Z := actualZeroSliceIdentification P
  let M := actualGeometricMarkingGroup P
  let F := actualWPStableFN g n st
  let ν := actualWPStableMeasure g n st
  let e := fun L hL => actualWPStableModuliEquiv g n L st hL
  have hFinite (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) : ν L hL univ ≠ ⊤ := by
    change actualWPStableMeasure g n st L hL univ ≠ ⊤
    rw [← map_actualWPStableModuliEquiv g n L st hL,
      Measure.map_apply (e L hL).measurable MeasurableSet.univ,preimage_univ]
    exact actualWPModuliMeasure_finite g n L st hL
  have hPreserve (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
      MeasurePreserving (e L hL).symm (ν L hL) ((G).wpMeasure g n L) := by
    refine ⟨(e L hL).symm.measurable,?_⟩
    change (actualWPStableMeasure g n st L hL).map (e L hL).symm = actualWPModuliMeasure g n L
    rw [← map_actualWPStableModuliEquiv g n L st hL]
    exact (e L hL).symm.map_map_symm
  have hZero : ((e L₀ h₀).symm : _ → _) = S.moduli ∘ Z.moduli := by
    funext x
    let z := Z.moduli.toMeasurableEquiv
    let d := (e L₀ h₀).trans z
    apply d.injective
    change z ((e L₀ h₀) ((e L₀ h₀).symm x)) = d (d.symm (z x))
    rw [MeasurableEquiv.apply_symm_apply,MeasurableEquiv.apply_symm_apply]
  let family : BorderedWP.ClassicalAuxiliaryFamily S := {
    coordinates := F
    action := fun L _ => BorderedWP.actualBorderedInversePrecompositionAction P L M
    measure := ν
    finite := hFinite
    charts := fun L hL => (actualWPStableMeasure_orbifold g n st L hL).some
    zero := Z
    zero_coordinates := fun x =>
      congrArg (F L₀ h₀).chart (Z.marked.symm_apply_apply x).symm
    zero_action := actual_zero_slice_marking_action M
    zero_measure := hZero ▸ hPreserve L₀ h₀ }
  exact ⟨family,fun L hL => (e L hL).symm,hPreserve,hZero⟩

/-- The actual canonical fixed measures on every physical length have
jointly measurable charts on every original zero-pattern face. -/
theorem exists_actual_canonical_WP_bordered_slices
    (hPositive : ∀ g n (st : Stable g n) j,
      PositiveParabolicPSL ((actualWPPeripheral g n st).generator j : PSL2)) :
    ∃ J : ClassicalBorderedSlices (actualCanonicalWPSource I h hPositive),
      ∀ g n (st : Stable g n) L hL,
        (J.typeSource g n st).family.measure L hL = actualWPStableMeasure g n st L hL ∧
        (J.typeSource g n st).toOriginal L hL = (actualWPStableModuliEquiv g n L st hL).symm := by
  let W := actualCanonicalWPSource I h hPositive
  let D (g n : ℕ) (st : Stable g n) :=
    actualCanonicalBorderedTypeSource I h g n st (hPositive g n st)
  obtain ⟨J,hJ⟩ := exists_actual_classicalBorderedSlices_of_fixed_WP_sources W D
  exact ⟨J,fun g n st L hL => hJ g n st L hL⟩

/-- The canonical positively marked WP source has exact physical fixed
slices and original joint measurable charts for every length face. -/
theorem exists_actual_canonical_positive_WP_bordered_slices :
    ∃ J : ClassicalBorderedSlices (actualCanonicalPositiveWPSource I h),
      ∀ g n (st : Stable g n) L hL,
        (J.typeSource g n st).family.measure L hL = actualWPStableMeasure g n st L hL ∧
        (J.typeSource g n st).toOriginal L hL = (actualWPStableModuliEquiv g n L st hL).symm :=
  exists_actual_canonical_WP_bordered_slices I h actualWPPeripheral_positive

end WP.V5.GenuineChildCut
