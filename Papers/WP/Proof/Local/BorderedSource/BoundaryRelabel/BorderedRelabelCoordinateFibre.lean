import Papers.WP.Proof.Local.CoreMarking.Geometry
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.BorderedFourHoledLengthFibre
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedRelabelling

/-! The reduced-word length-fibre derivative is a derivative of the
actual pulled-back coordinate transition on the original two slices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedWP

/-- Vary the original physical twist coordinate and retain its
positive original cuff lengths. -/
def borderedFNTwistCoordinate {g n : ℕ} (i : Fin (pantsDimension g n))
    (p : PositiveFNDomain g n) (t : ℝ) : PositiveFNDomain g n :=
  ⟨(p.val.1,fun j => p.val.2 j + if j=i then t else 0),p.property⟩

/-- The specified reduced two-sided deck word makes the actual coordinate
transition's new length continuous with a continuous derivative and at
most one critical point on every old physical twist line. -/
theorem original_bordered_relabelling_coordinate_length_fibre_regular_of_related
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P₀ : PeripheralSystem R.val n}
    {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (D : ReferencePants R P₀ g) (C₀ : BorderedWP.ClassicalFNCoordinates D L)
    (C₁ : BorderedWP.ClassicalFNCoordinates D (L ∘ σ))
    (r : PeripheralRelabelling P₀ σ)
    (i j : Fin (pantsDimension g n))
    (rho : BorderedWP.MarkedRepresentation P₀ L)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (P : SL(2, ℝ)) (hP : NormalizesImageAxis rho.val (D.axis i).deck P)
    (b : PSLAxis R.val) (hB : pslConjugateOrInverse b.deck (r.deck (D.axis j).deck))
    (y z : Deck R.val) (hyz : y*z = b.deck)
    (hy : y ∈ componentStabilizer (D.axis i) (D.sides i).left)
    (hz : z ∈ componentStabilizer (D.axis i) (D.sides i).right)
    (hY : ¬ Commute (D.axis i).deck y) (hZ : ¬ Commute (D.axis i).deck z) :
    let T := (C₀.chart.symm.trans (r.markedHomeomorph P₀ L)).trans C₁.chart
    let x := C₀.chart (BorderedWP.toMarkedClass rho)
    ∃ d : ℝ → ℝ,
      (∀ t, HasDerivAt (fun u : ℝ => (T (borderedFNTwistCoordinate i x u)).val.1 j) (d t) t) ∧
      Continuous d ∧ {t : ℝ | d t = 0}.Subsingleton := by
  classical
  choose tau hTau _ using (fun t : ℝ => C₀.physicalTwists rho i t)
  obtain ⟨d,hd,hCont,hCrit⟩ :=
    actual_bordered_twice_crossing_length_fibre_regular D i rho tau l P hP hTau b y z hyz hy hz hY hZ
  let T := (C₀.chart.symm.trans (r.markedHomeomorph P₀ L)).trans C₁.chart
  let x := C₀.chart (BorderedWP.toMarkedClass rho)
  have hLength :
      (fun u : ℝ => (T (borderedFNTwistCoordinate i x u)).val.1 j) =
        fun u : ℝ => physicalLength ((tau u).val.hom b.deck) := by
    funext u
    have hx : C₀.chart (BorderedWP.toMarkedClass (tau u)) = borderedFNTwistCoordinate i x u :=
      Subtype.ext (C₀.actualTwist rho (tau u) i u (hTau u))
    rw [← hx]
    change (C₁.chart (r.markedHomeomorph P₀ L (C₀.chart.symm
      (C₀.chart (BorderedWP.toMarkedClass (tau u)))))).val.1 j = _
    rw [C₀.chart.symm_apply_apply]
    have hC := C₁.actualLength (r.move P₀ L (tau u)) j
    change (C₁.chart (r.markedHomeomorph P₀ L (BorderedWP.toMarkedClass (tau u)))).val.1 j =
      physicalLength ((tau u).val.hom (r.deck (D.axis j).deck)) at hC
    obtain ⟨c,hc | hc⟩ := hB
    · simpa only [hc,map_mul,map_inv,WP.V5.Local.CoreMarking.physicalLength_conjugate] using hC
    · simpa only [hc,map_mul,map_inv,WP.V5.Local.CoreMarking.physicalLength_conjugate,
        WP.V5.Local.CoreMarking.physicalLength_inv] using hC
  exact ⟨d,fun t => hLength.symm ▸ hd t,hCont,hCrit⟩

/-- The specified reduced two-sided deck word makes the actual coordinate
transition's new length continuous with a continuous derivative and at
most one critical point on every old physical twist line. -/
theorem original_bordered_relabelling_coordinate_length_fibre_regular
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P₀ : PeripheralSystem R.val n}
    {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (D : ReferencePants R P₀ g) (C₀ : BorderedWP.ClassicalFNCoordinates D L)
    (C₁ : BorderedWP.ClassicalFNCoordinates D (L ∘ σ))
    (r : PeripheralRelabelling P₀ σ)
    (i j : Fin (pantsDimension g n))
    (rho : BorderedWP.MarkedRepresentation P₀ L)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (P : SL(2, ℝ)) (hP : NormalizesImageAxis rho.val (D.axis i).deck P)
    (b : PSLAxis R.val) (hB : b.deck = r.deck (D.axis j).deck)
    (y z : Deck R.val) (hyz : y*z = b.deck)
    (hy : y ∈ componentStabilizer (D.axis i) (D.sides i).left)
    (hz : z ∈ componentStabilizer (D.axis i) (D.sides i).right)
    (hY : ¬ Commute (D.axis i).deck y) (hZ : ¬ Commute (D.axis i).deck z) :
    let T := (C₀.chart.symm.trans (r.markedHomeomorph P₀ L)).trans C₁.chart
    let x := C₀.chart (BorderedWP.toMarkedClass rho)
    ∃ d : ℝ → ℝ,
      (∀ t, HasDerivAt (fun u : ℝ => (T (borderedFNTwistCoordinate i x u)).val.1 j) (d t) t) ∧
      Continuous d ∧ {t : ℝ | d t = 0}.Subsingleton := by
  apply original_bordered_relabelling_coordinate_length_fibre_regular_of_related D C₀ C₁ r i j rho l P hP
    b _ y z hyz hy hz hY hZ
  exact ⟨1,Or.inl (by simpa only [one_mul,inv_one,mul_one] using hB.symm)⟩

#print axioms original_bordered_relabelling_coordinate_length_fibre_regular_of_related
#print axioms original_bordered_relabelling_coordinate_length_fibre_regular

end WP.V5.BoundaryRelabelProposal
