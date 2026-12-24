import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualPeripheralMarkingProperness
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualClosedFrickeConjugators
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalFrickeCompactWords
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalMarkedFrickeGlobalSection
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualJointOrbifoldProperAction

/-! Compact transporters for the actual original marking action and the
matching exact joint WP source throughout each physical length face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.Joint WP.V5.Local.BorderedWP

/-- The actual total marking action has compact transporters in its
genuine original Fricke topology. -/
theorem actual_total_marking_properlyDiscontinuous
    {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n))
    (M : GeometricMarkingGroup P) :
    letI := actualTotalMarkedAction P Z M
    ProperlyDiscontinuousSMul (MappingClass P M) (TotalMarkedClass P Z) := by
  let : RegularSpace (TotalMarkedClass P Z) := actual_totalMarkedFricke_regularSpace P Z
  by_cases hn : n = 0
  · subst n
    apply actualTotalMarkedAction_properlyDiscontinuous_of_compact_holonomy_control P Z M
      (exists_compact_actual_totalMarkedFricke_lift P Z)
      (actual_total_fricke_finite_compact_words P Z)
    intro A B hA _
    have hZero (ρ : TotalRepresentation P Z) : ρ.val.1.val = fun _ => (0 : ℝ) := by
      funext i
      exact Fin.elim0 i
    let j (ρ : TotalRepresentation P Z) : BorderedWP.MarkedRepresentation P (fun _ => 0) :=
      ⟨ρ.val.2, hZero ρ ▸ ρ.property⟩
    have hj : Continuous j := (continuous_snd.comp continuous_subtype_val).subtype_mk _
    obtain ⟨C, hC, hF⟩ := actual_closed_marked_fricke_compact_conjugators P (j '' A) (hA.image hj)
    exact ⟨C, hC, fun ρ hρ _ _ _ _ c _ => hF (j ρ) (mem_image_of_mem j hρ) c⟩
  · exact actual_total_peripheral_marking_properlyDiscontinuous_of_compact_words P Z M
      ⟨0, Nat.pos_of_ne_zero hn⟩ (actual_total_fricke_finite_compact_words P Z)

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
  {S : ClassicalWPTypeSource B g n hs}

/-- A joint original physical FN chart is enough to construct the existing
joint WP source using the original same fixed-slice measures. -/
theorem exists_actual_jointBorderedTypeSource_of_physical_homeomorph
    (D : ClassicalBorderedTypeSource S) (Z : Set (Fin n))
    (chart : TotalMarkedClass S.referencePeripheral Z ≃ₜ LengthFace n Z × PositiveFNDomain g n)
    (hChart : ∀ (L : LengthFace n Z) (x : BorderedWP.MarkedClass S.referencePeripheral L.val),
      chart (markedSlice S.referencePeripheral L x) =
        (L, (D.family.coordinates L.val L.nonnegative).chart x)) :
    Nonempty (JointBorderedTypeSource D Z) :=
  exists_actual_jointBorderedTypeSource_of_proper_action D Z chart hChart
    (actual_total_marking_properlyDiscontinuous S.referencePeripheral Z S.markingGroup)

end WP.V5.Local.BorderedSource
