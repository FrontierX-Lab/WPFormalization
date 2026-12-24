import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualClosedFrickeDirichlet
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualMarkedFrickeCompactLifts
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualMarkingPropernessReduction
import Papers.WP.Proof.Local.BallBorel.WindowFiniteness

/-! On a closed surface an actual nearest deck translate reduces each
conjugator to a compact geometric displacement window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicDirichlet

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 0)

private theorem actual_closed_marked_fricke_reduce_to_dirichlet
    (ρ : MarkedRepresentation P (fun _ => 0)) (c : PSL2) :
    ∃ d : Deck R.val,
      (ρ.val.hom d * c) • UpperHalfPlane.I ∈ nativeClosedDirichlet ρ.val.hom.range := by
  let Γ := markedImage ρ
  let l := surfaceLift Γ
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let o := UpperHalfPlane.I
  let a := (nearestDeck l.group o (c • o))⁻¹
  obtain ⟨d, hd⟩ := (l.equivalence a).property
  refine ⟨d, ?_⟩
  have hD := nearest_inverse_mem_dirichletCell l.group o (c • o)
  change a • (c • o) ∈ dirichletCell l.group o at hD
  intro b
  let B := l.equivalence.symm b
  have hB (z : ℍ) : b • z = B • z := by
    change (b : PSL2) • z = (B : SL(2, ℝ)) • z
    rw [← lift_action (Deck Γ) l B, l.equivalence.apply_symm_apply]
  have hA : ρ.val.hom d • (c • o) = a • (c • o) := by
    rw [hd]
    exact lift_action (Deck Γ) l a (c • o)
  change dist ((ρ.val.hom d * c) • o) o ≤ dist ((ρ.val.hom d * c) • o) (b • o)
  rw [mul_smul, hA, hB]
  exact hD B

/-- A compact family of original closed holonomies gives a uniform
compact set of corrected conjugators for the true deck action. -/
theorem actual_closed_marked_fricke_compact_conjugators
    (A : Set (MarkedRepresentation P (fun _ => 0))) (hA : IsCompact A) :
    ∃ C : Set PSL2, IsCompact C ∧ ∀ ρ ∈ A, ∀ c : PSL2,
      ∃ d : Deck R.val, ρ.val.hom d * c ∈ C := by
  classical
  choose U r hU hOwn hDir using (fun x : A =>
    actual_closed_marked_fricke_locally_bounded_dirichlet P x.val)
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover U hU
    (fun ρ hρ => mem_iUnion.mpr ⟨⟨ρ, hρ⟩, hOwn ⟨ρ, hρ⟩⟩)
  refine ⟨⋃ x ∈ s, window (r x),
    s.finite_toSet.isCompact_biUnion (fun x _ => BallBorel.isCompact_window (r x)), ?_⟩
  intro ρ hρ c
  obtain ⟨x, hxs, hxρ⟩ := mem_iUnion₂.mp (hs hρ)
  obtain ⟨d, hd⟩ := actual_closed_marked_fricke_reduce_to_dirichlet P ρ c
  refine ⟨d, mem_iUnion₂.mpr ⟨x, hxs, ?_⟩⟩
  change dist UpperHalfPlane.I ((ρ.val.hom d * c) • UpperHalfPlane.I) ≤ r x
  rw [dist_comm]
  exact mem_closedBall.mp (hDir x ρ hxρ hd)

/-- The original fixed closed marking action has compact transporters,
using the actual physical FN chart and the cofinite original deck. -/
theorem actual_closed_marking_properlyDiscontinuous
    {g : ℕ} {D : ReferencePants R P g}
    (F : BorderedWP.ClassicalFNCoordinates D (fun _ => 0)) (M : GeometricMarkingGroup P) :
    letI := (actualBorderedInversePrecompositionAction P (fun _ => 0) M).action
    ProperlyDiscontinuousSMul (MappingClass P M) (BorderedWP.MarkedClass P (fun _ => 0)) := by
  apply actual_bordered_marking_properlyDiscontinuous_of_compact_holonomy_control P (fun _ => 0) M
    (exists_compact_actual_marked_fricke_lift F) (actual_zero_fricke_finite_compact_words P)
  intro A B hA _
  obtain ⟨C, hC, hF⟩ := actual_closed_marked_fricke_compact_conjugators P A hA
  exact ⟨C, hC, fun ρ hρ _ _ _ c _ => hF ρ hρ c⟩

end WP.V5.Local.BorderedSource
