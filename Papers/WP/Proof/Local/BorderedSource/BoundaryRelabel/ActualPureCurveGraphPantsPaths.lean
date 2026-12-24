import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCurveGraphPantsPaths
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualGeometricPantsPaths

/-! The shared-cuff fibre reduction uses the original geometric graph
before choosing any physical marked measure coordinates. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements

/-- The same projected curve, or a genuine disjoint edge on the original
surface. Based changes leave the underlying geodesic trace fixed. -/
def ActualCurveTraceStep {Γ : SurfaceGroup} (a b : ActualSimpleOriginalCurve Γ) : Prop :=
  curveTrace a.val = curveTrace b.val ∨ Disjoint (curveTrace a.val) (curveTrace b.val)

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}

/-- In rank at least two, the original geometric pants graph is connected
once the actual simple curve graph and each shared-cuff fibre are connected. -/
theorem actual_geometric_pants_paths_of_disjoint_curve_paths
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hRank : 2 ≤ pantsDimension g n)
    (hCurves : ∀ a b : ActualSimpleOriginalCurve R.val,
      Relation.ReflTransGen ActualCurveTraceStep a b)
    (hCommon : ∀ (a : ActualSimpleOriginalCurve R.val) (D E : ReferencePants R P g),
      (∃ i, curveTrace (D.axis i) = curveTrace a.val) →
      (∃ j, curveTrace (E.axis j) = curveTrace a.val) →
      Relation.ReflTransGen (OriginalGeometricPantsMove l) D E)
    (D E : ReferencePants R P g) :
    Relation.ReflTransGen (OriginalGeometricPantsMove l) D E := by
  let i : Fin (pantsDimension g n) := ⟨0,by omega⟩
  let a : ActualSimpleOriginalCurve R.val := ⟨D.axis i,D.simple i⟩
  let b : ActualSimpleOriginalCurve R.val := ⟨E.axis i,E.simple i⟩
  suffices hLift : ∀ {b : ActualSimpleOriginalCurve R.val},
      Relation.ReflTransGen ActualCurveTraceStep a b →
      ∀ E : ReferencePants R P g, (∃ j, curveTrace (E.axis j) = curveTrace b.val) →
        Relation.ReflTransGen (OriginalGeometricPantsMove l) D E from
    hLift (hCurves a b) E ⟨i,rfl⟩
  intro b h
  induction h with
  | refl =>
    exact fun E hE => hCommon a D E ⟨i,rfl⟩ hE
  | @tail b c _ hBC ih =>
    intro E hE
    rcases hBC with hEq | hDisjoint
    · obtain ⟨j,hj⟩ := hE
      exact ih E ⟨j,hj.trans hEq.symm⟩
    · obtain ⟨F,⟨j,hj⟩,⟨k,hk⟩⟩ :=
        exists_actual_reference_pants_containing_curve_edge l hRank D b c hDisjoint
      exact (ih F ⟨j,congrArg curveTrace hj⟩).trans (hCommon c F E ⟨k,congrArg curveTrace hk⟩ hE)

end WP.V5.BoundaryRelabelProposal
