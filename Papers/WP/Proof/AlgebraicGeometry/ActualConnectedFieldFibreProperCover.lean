import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteDomainCoverOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Stalk

/-! Connectedness of actual field fibres descends from an open on an
actual proper surjective cover to the corresponding original open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1050000 in
-- Compare the original field fibres after the actual residue field extension.
/-- Connectedness of every literal field fibre pulled back to an actual
cover descends to every field point whose image lies in that cover. -/
theorem actualConnectedFieldFibre_of_coverPoint {X S T : Scheme.{0}}
    (p : X ⟶ S) (q : T ⟶ S) {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ S)
    (hy : y (IsLocalRing.closedPoint K) ∈ Set.range q)
    (h : ∀ (L : Type) [Field L] (z : Spec (CommRingCat.of L) ⟶ T),
      ConnectedSpace ↥(pullback p (z ≫ q))) : ConnectedSpace ↥(pullback p y) := by
  obtain ⟨x, hx⟩ := hy
  obtain ⟨z, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := y)
    x (IsLocalRing.closedPoint K) hx
  let P := pullback q y
  let E := P.residueField z
  let s := P.fromSpecResidueField z
  let a := s ≫ pullback.fst q y
  let b := s ≫ pullback.snd q y
  have hab : a ≫ q = b ≫ y := by simp only [a, b, Category.assoc, pullback.condition]
  let : ConnectedSpace ↥(pullback p (b ≫ y)) := hab ▸ h (↥E) a
  let F := (IsPullback.of_hasPullback (pullback.snd p y) b).paste_horiz
    (IsPullback.of_hasPullback p y)
  let u := F.isoPullback.inv ≫ pullback.fst (pullback.snd p y) b
  let : Surjective b := ⟨fun x => ⟨IsLocalRing.closedPoint E, Subsingleton.elim _ x⟩⟩
  let : Surjective (pullback.fst (pullback.snd p y) b) :=
    MorphismProperty.pullback_fst _ _ (inferInstanceAs (Surjective b))
  let : Surjective u := inferInstanceAs
    (Surjective (F.isoPullback.inv ≫ pullback.fst (pullback.snd p y) b))
  exact u.surjective.connectedSpace u.continuous

/-- Every original field point in the open where the proper surjective
cover stays inside the chosen open has connected original fibre. -/
theorem actualConnectedFieldFibre_on_properCoverInsideOpen {X S T V : Scheme.{0}}
    (p : X ⟶ S) (q : T ⟶ S) [IsProper q] [Surjective q]
    (j : V ⟶ T) [IsOpenImmersion j]
    (h : ∀ (L : Type) [Field L] (z : Spec (CommRingCat.of L) ⟶ V),
      ConnectedSpace ↥(pullback p (z ≫ j ≫ q))) :
    ∀ (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S),
      y (IsLocalRing.closedPoint K) ∈ actualProperCoverInsideOpen q j →
        ConnectedSpace ↥(pullback p y) := by
  intro K _ y hy
  obtain ⟨x, hx⟩ := q.surjective (y (IsLocalRing.closedPoint K))
  have hj : x ∈ Set.range j := by
    by_contra hN
    exact hy ⟨x, hN, hx⟩
  obtain ⟨z, rfl⟩ := hj
  have hz : y (IsLocalRing.closedPoint K) ∈ Set.range (j ≫ q) := ⟨z, hx⟩
  exact actualConnectedFieldFibre_of_coverPoint p (j ≫ q) y hz h

end WP.AlgebraicGeometry.MarkedCurves
