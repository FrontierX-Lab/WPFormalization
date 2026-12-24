import Papers.WP.Proof.Spectral.Joint.MeasurableUnitFrame
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! Measurable unit frames for the actual labelled cusps on WP moduli. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP (cofiniteCoordinatesOfActualZeroSlice)
open WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

local notation "q" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "I₀" =>
  (Cutting.commonGeometry Sparse.Cubic.geometric_higher).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀

private theorem labelled_generator_of_transport {n : ℕ} {Γ Δ : SurfaceGroup}
    (eq : Γ = Δ) (C : LabelledCuspGeometry Δ n) (j : Fin n) :
    let D : LabelledCuspGeometry Γ n := eq.symm ▸ C
    q (D.atlas.generator (D.labels j)) = (C.peripheral.generator j : PSL2) := by
  subst Γ
  exact (C.lift.projects _).trans (C.generator_eq j).symm

set_option maxHeartbeats 2200000 in
-- Transport back to the exact chosen cofinite representative of the marked WP source.
/-- Each original label selects a Borel unit coordinate on the unmarked WP space.
The conjugated generator agrees in PSL, including its orientation. -/
theorem actual_joint_measurable_cusp_frame (g n : ℕ) (st : Stable g n) (j : Fin n) :
    ∃ c : actualWPModuli g n (fun _ => 0) → PSL2, Measurable c ∧
      ∀ x, let D := ((W₀).typeData g n st).sourceCusps x
           c x * q (parabolicA 1) * (c x)⁻¹ = q (D.atlas.generator (D.labels j)) := by
  let R := actualWPReference g n st
  let P := actualWPPeripheral g n st
  let L : Fin n → ℝ := fun _ => 0
  let hL : ∀ i, 0 ≤ L i := fun _ => le_rfl
  let F := cofiniteCoordinatesOfActualZeroSlice (actualWPStableFN g n st L hL)
  let hSource := exists_actual_WP_stable_curve_source g n st
  let s := hSource.choose
  let C := hSource.choose_spec.choose
  have hs : Measurable s := hSource.choose_spec.choose_spec.1
  let ρ₀ := original_cofinite_reference_inclusion P
  have hPos (i : Fin n) : PositiveParabolicPSL (ρ₀.val.hom (P.generator i)) :=
    actualWPPeripheral_positive g n st i
  have hor (x : actualWPModuli g n L) (i : Fin n) :
      PositiveParabolicPSL ((s x).val.hom (P.generator i)) :=
    actual_positive_peripheral_orientation_on_marked_FN F ρ₀ i (hPos i) (s x)
  let p (x : actualWPModuli g n L) := (s x).val.hom (P.generator j)
  have hp : Measurable p :=
    (continuous_representation_evaluation R (P.generator j)).measurable.comp
      (measurable_subtype_coe.comp hs)
  obtain ⟨u,hu,he⟩ := UnitFrame.exists_measurable_unit_frame
  refine ⟨fun x => u (p x), hu.comp hp, ?_⟩
  intro x
  dsimp only
  refine (he (p x) (hor x j)).trans ?_
  have hC := hSource.choose_spec.choose_spec.2.2
  have hPeriph : (C x).peripheral = markedImagePeripheral (s x) :=
    actual_signed_marked_cusp_peripheral_eq_of_positive (s x) (C x) (hC x) (hor x)
  have hpt : p x = ((C x).peripheral.generator j : PSL2) := by
    rw [hPeriph]
    rfl
  rw [hpt]
  symm
  apply labelled_generator_of_transport
  let S := actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
  let A := actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
  have hm : A.model g n x = actualCofiniteQuotientSource (cofiniteMarkedImage (s x)) (C x) := by
    change (actualWPCofiniteCurveData g n).model x = _
    unfold actualWPCofiniteCurveData
    rw [dite_eq_left st]
    rfl
  have he {B D : BorderedGeometry.{0, 0}} (h : B = D)
      (u : DeckRegularity B.surface) (v : DeckRegularity D.surface) :
      sourceGroup B.surface u = sourceGroup D.surface v := by
    cases h
    rfl
  exact (he hm (S.regularity g n st x)
    (actualCofiniteQuotientSource_regularity (cofiniteMarkedImage (s x)) (C x))).trans
    (actualCofiniteQuotientSource_group (cofiniteMarkedImage (s x)) (C x) _)

end WP.V5.GenuineChildCut
