import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCofiniteRootedCurveLaw
import Papers.WP.Proof.Local.WeilPetersson.ActualStableCofiniteWPSource

/-! The original cofinite WP probability of each stable type carries the
complete physical primitive catalogue, literal planar labels and whole
area-rooted measured quotient on one choice of marked source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.Statements WP.V5.Stage1.NativeQuotient
open WP.V5.Local.CutTree WP.V5.Local.WordMinimum WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
set_option maxHeartbeats 900000 in
-- The chart, cusp lift, curve type and measure all depend on the original peripheral system.
/-- The same original stable cofinite WP measure supports the genuine
primitive and planar counts and the whole physical area-rooted law. -/
theorem exists_actual_stable_cofinite_WP_curve_law (g n : ℕ) (st : WP.Stable g n) :
    ∃ (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val n) (D : ReferencePants R P g)
      (F : ClassicalFNCoordinates D) (μ : Measure (UnmarkedClass P)),
      Nonempty (OrbifoldMeasureCharts P F (actualGeometricMarkingGroup P)
        (actualInversePrecompositionAction P (actualGeometricMarkingGroup P))
        (MeasurableEquiv.refl _) μ) ∧
      0 < μ univ ∧ μ univ ≠ ⊤ ∧ IsProbabilityMeasure ((μ univ)⁻¹ • μ) ∧
      ∃ (s : UnmarkedClass P → FN.MarkedRepresentation P) (hs : Measurable s)
        (C : ∀ x, LabelledCuspGeometry (FN.markedImage (s x)) n),
        RightInverse s FN.toUnmarkedClass ∧
        (∀ x, (C x).peripheral = markedImagePeripheral (s x)) ∧
        let Γ (x : UnmarkedClass P) := cofiniteMarkedImage (s x)
        let B (x : UnmarkedClass P) := actualCofiniteQuotientSource (Γ x) (C x)
        let h (x : UnmarkedClass P) := actualCofiniteQuotientSource_regularity (Γ x) (C x)
        let l := surfaceLift R.val
        let : DiscreteTopology l.group := lift_discrete (Deck R.val) l
        let : IsCancelSMul (Deck R.val) ℍ :=
          native_free_of_torsionFree (Deck R.val) R.val.property.2
        let : IsCancelSMul l.group ℍ := lift_free (Deck R.val) l
        let p (x : UnmarkedClass P) := actualCofiniteCurvePlanarSide (g := g) l (s x) (C x)
        (∀ x, (B x).genus = g ∧ (B x).cusps = n ∧ (B x).boundaries = 0) ∧
        (∀ ρ : FN.MarkedRepresentation P,
          let x := FN.toUnmarkedClass ρ
          IsSameLabelledSource P ρ (sourceGroup (B x).surface (h x))
            (actualCofiniteQuotientSource_groupCusps (Γ x) (C x) (h x)).peripheral) ∧
        (∀ x c S, p x c = some S → actualCofiniteCurveSimple (s x) (C x) c ∧ 2 ≤ S.card) ∧
        (∀ L, Measurable (fun x => Nat.card {c : (B x).curves.Primitive //
          (B x).curves.length c ≤ L})) ∧
        (∀ k L, Measurable (fun x => Nat.card {c : (B x).curves.Primitive //
          (B x).curves.length c ≤ L ∧ ∃ S : Finset (Fin n), p x c = some S ∧ S.card = k})) ∧
        IsProbabilityMeasure (actualCofiniteRootedCurveLaw s hs ((μ univ)⁻¹ • μ)) := by
  obtain ⟨R,P,D,F,μ,hO,hPos,hFinite,hProb,s,C,hs,hsq,hC,_hGroup,hGen,hSource⟩ :=
    exists_actual_stable_cofinite_WP_native_source_and_peripherals g n st
  refine ⟨R,P,D,F,μ,hO,hPos,hFinite,hProb,s,hs,C,hsq,hC,?_⟩
  dsimp only
  let l := surfaceLift R.val
  let : DiscreteTopology l.group := lift_discrete (Deck R.val) l
  let : IsCancelSMul (Deck R.val) ℍ :=
    native_free_of_torsionFree (Deck R.val) R.val.property.2
  let : IsCancelSMul l.group ℍ := lift_free (Deck R.val) l
  let : IsProbabilityMeasure ((μ univ)⁻¹ • μ) := hProb
  exact ⟨hGen,hSource,
    fun x c S h => actual_cofinite_curve_planarSide_simple_stable l (s x) (C x) D c S h,
    measurable_actual_selected_cofinite_primitive_count l s C hs,
    measurable_actual_selected_cofinite_planar_count (g := g) l s C hs,
    (actual_cofinite_rooted_curve_law_probability s hs ((μ univ)⁻¹ • μ)).1⟩

end WP.V5.GenuineChildCut
