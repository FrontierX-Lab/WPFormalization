import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPhysicalTwistUniqueness
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCommonCuffChartCovariance

/-! The full actual cuff deformation transports between bordered
geometric slices and yields an actual representative with its new
coordinate normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource

/-- The geometric comparison of a selected cuff transports the actual
physical twist in either kind of original cut while preserving its
marked conjugacy class. -/
theorem original_bordered_transport_actual_physical_twist
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D E : ReferencePants R P g} {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (r : PeripheralRelabelling P σ) (i j : Fin (pantsDimension g n))
    (hWall : r.lift '' axisWall (E.axis j) = axisWall (D.axis i))
    (s : ℤ) (hs : s = 1 ∨ s = -1) (hDeck : r.deck (E.axis j).deck = (D.axis i).deck^s)
    (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ)
    (ht : BorderedWP.PhysicalTwistRelation D i rho tau t) :
    ∃ eta : BorderedWP.MarkedRepresentation P (L ∘ σ),
      BorderedWP.toMarkedClass eta = BorderedWP.toMarkedClass (r.move P L tau) ∧
      BorderedWP.PhysicalTwistRelation E j (r.move P L rho) eta t := by
  have hBoth := original_oriented_marking_cuff_side_sign R.val (E.axis j) (D.axis i)
    (E.sides j) (D.sides i) (D.simple i) r.lift r.deck r.lift_isotopy
    r.lift_equivariant hWall s hs hDeck
  let flip := decide (s = -1)
  have hLeft : r.lift '' componentRegion (E.axis j) (E.sides j).left =
      componentRegion (D.axis i) (if flip then (D.sides i).right else (D.sides i).left) := by
    rcases hs with h | h <;> simpa [flip,h] using hBoth.1
  have hRight : r.lift '' componentRegion (E.axis j) (E.sides j).right =
      componentRegion (D.axis i) (if flip then (D.sides i).left else (D.sides i).right) := by
    rcases hs with h | h <;> simpa [flip,h] using hBoth.2
  have hL := actual_cuff_region_stabilizer_transport R.val (E.axis j) (D.axis i)
    _ _ r.lift r.deck r.lift_equivariant hLeft
  have hR := actual_cuff_region_stabilizer_transport R.val (E.axis j) (D.axis i)
    _ _ r.lift r.deck r.lift_equivariant hRight
  have hLm (v : Deck R.val) (hv : v ∈ componentStabilizer (E.axis j) (E.sides j).left) :
      r.deck v ∈ componentStabilizer (D.axis i) (if flip then (D.sides i).right else (D.sides i).left) :=
    hL ▸ ⟨v,hv,rfl⟩
  have hRm (v : Deck R.val) (hv : v ∈ componentStabilizer (E.axis j) (E.sides j).right) :
      r.deck v ∈ componentStabilizer (D.axis i) (if flip then (D.sides i).left else (D.sides i).right) :=
    hR ▸ ⟨v,hv,rfl⟩
  have hSameSep := physical_cuff_marked_separating_iff (D.sides i) (E.sides j)
    r.lift r.deck r.lift_equivariant flip hLeft hRight
  have hTime : (if flip then -((s : ℝ)*t) else (s : ℝ)*t) = t := by
    rcases hs with h | h <;> norm_num [flip,h]
  have hEta (d : PSL2) :
      ∃ eta : BorderedWP.MarkedRepresentation P (L ∘ σ),
        BorderedWP.toMarkedClass eta = BorderedWP.toMarkedClass (r.move P L tau) ∧
        eta.val = ⟨(MulAut.conj d).toMonoidHom.comp (r.move P L tau).val.hom⟩ := by
    obtain ⟨eta,hC,hH⟩ := original_bordered_postconjugated_representative (r.move P L tau) d
    refine ⟨eta,hC,?_⟩
    apply (show Injective (fun x : FN.Representation R => x.hom) from by
      rintro ⟨f⟩ ⟨g⟩ h
      exact congrArg FN.Representation.mk h)
    ext b
    exact hH b
  obtain ⟨Aframe,hA | ⟨A,hPresent,hA⟩⟩ := ht
  · obtain hB | ⟨B,_⟩ := E.presentation j
    · obtain ⟨B,d,hMove⟩ := relative_separating_physical_twist_transport (D.sides i) (E.sides j)
        r.deck s hs hDeck flip hLm hRm rho.val tau.val Aframe t hA.2
      obtain ⟨eta,hClass,hEta⟩ := hEta d
      refine ⟨eta,hClass,B,Or.inl ⟨hB,?_⟩⟩
      rw [hEta]
      exact hTime ▸ hMove
    · exact ((hSameSep.mp hA.1.1) B.stableLetter B.sideImage).elim
  · obtain hB | ⟨B,hB⟩ := E.presentation j
    · exact ((hSameSep.mpr hB.1) A.stableLetter A.sideImage).elim
    · have hWord := physical_nonseparating_stable_letter_marked_coset A B
        r.lift r.deck r.lift_equivariant flip hLeft hRight
      obtain ⟨Bframe,d,hMove⟩ := relative_nonseparating_physical_twist_transport A B
        r.deck.toMonoidHom s hs hDeck flip hLm hWord rho.val tau.val Aframe t hA
      obtain ⟨eta,hClass,hEta⟩ := hEta d
      refine ⟨eta,hClass,Bframe,Or.inr ⟨B,hB,?_⟩⟩
      rw [hEta]
      exact hTime ▸ hMove

#print axioms original_bordered_transport_actual_physical_twist

end WP.V5.BoundaryRelabelProposal
