import Papers.WP.Proof.Local.CoreSL.BoundaryFactory
import Papers.WP.Proof.Local.CoreMarking.Geometry

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreEndsDictionary
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut

lemma core_invariant_sl (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma)) :
    Invariant l.group (CoreCover.coreDomain Gamma.val.group) := by
  intro a z hz
  change (a : SL(2,ℝ)) • z ∈ _
  rw [←lift_action (Deck Gamma) l a,←coreDomain_smul Gamma (l.equivalence a)]
  exact ⟨z,hz,rfl⟩

/-- Whole actual closed core point spaces agree, fixed on H2 reps. -/
def corePointHomeomorph (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma)) :
    Space l.group (CoreCover.coreDomain Gamma.val.group) ≃ₜ
      ↥(projection Gamma '' CoreCover.coreDomain Gamma.val.group) := by
  refine ((quotientHomeomorph Gamma l).image _).trans (Homeomorph.setCongr ?_)
  unfold imageDomain
  rw [Set.image_image]
  rfl

/-- Native restricted-domain boundary and literal PSL core boundary retain
exactly the same physical circles. -/
def coreBoundaryHomeomorph (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma)) :
    boundary l.group (CoreCover.coreDomain Gamma.val.group) ≃ₜ CoreBoundary Gamma :=
  (boundaryPhysicalHomeomorph l.group (CoreCover.coreDomain Gamma.val.group)
    (core_invariant_sl Gamma l) (CoreCover.coreDomain_closed Gamma.val.group)).trans
      (physicalCoreHomeomorph Gamma l _ rfl)

lemma boundary_count_eq (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    {k : ℕ} (B : BoundarySystem Gamma k) :
    Nat.card (ConnectedComponents (boundary l.group (CoreCover.coreDomain Gamma.val.group)))=k := by
  calc
    _ = Nat.card (ConnectedComponents (CoreBoundary Gamma)) :=
      Nat.card_congr (componentEquiv (coreBoundaryHomeomorph Gamma l))
    _ = k := by rw [←Nat.card_congr B.componentIndex]; simp

end WP.V5.Local.CoreEndsDictionary
