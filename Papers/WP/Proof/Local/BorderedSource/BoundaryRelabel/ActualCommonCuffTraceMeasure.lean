import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCuffTraceTransport
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCommonCuffChartCovariance
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningFinitePeripheralSigns
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SignedCommonCuffMeasure

/-! The original common physical cuff need only match downstairs.
Basing the chosen lift at the cuff changes the holonomy by conjugacy,
and therefore preserves its action on the original marked class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.CuspOpening
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

/-- Rebase a given original relative marking at a translated lift. -/
def PeripheralRelabelling.atDeckLift {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {σ : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P σ) (d : Deck R.val) :
    PeripheralRelabelling P σ where
  deck := r.deck.trans (MulAut.conj d⁻¹)
  peripheral i := by
    obtain ⟨k,hk | hk⟩ := r.peripheral i
    · refine ⟨d⁻¹*k,Or.inl ?_⟩
      simp only [MulEquiv.trans_apply,MulAut.conj_apply,inv_inv,hk]
      group
    · refine ⟨d⁻¹*k,Or.inr ?_⟩
      simp only [MulEquiv.trans_apply,MulAut.conj_apply,inv_inv,hk]
      group
  lift := r.lift.trans (Homeomorph.smul ((d : PSL2)⁻¹))
  lift_isotopy := opening_isotopy_trans r.lift_isotopy (psl_smul_isotopicToIdentity _)
  lift_equivariant g z := by
    have hd : (r.deck.trans (MulAut.conj d⁻¹)) g = d⁻¹ * r.deck g * d := by
      simp only [MulEquiv.trans_apply,MulAut.conj_apply,inv_inv]
    rw [hd]
    change (d : PSL2)⁻¹ • r.lift ((g : PSL2) • z) =
      ((d : PSL2)⁻¹ *(r.deck g : PSL2) * (d : PSL2)) • ((d : PSL2)⁻¹ • r.lift z)
    rw [r.lift_equivariant]
    simp only [mul_smul,smul_inv_smul]

/-- Changing this lift does not change its homeomorphism on conjugacy
classes of actual marked bordered holonomies. -/
theorem PeripheralRelabelling.atDeckLift_markedHomeomorph
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {σ : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P σ) (d : Deck R.val) (L : Fin n → ℝ) :
    (r.atDeckLift d).markedHomeomorph P L = r.markedHomeomorph P L := by
  apply Homeomorph.ext
  intro p
  obtain ⟨rho,rfl⟩ := Quot.exists_rep p
  change BorderedWP.toMarkedClass ((r.atDeckLift d).move P L rho) =
    BorderedWP.toMarkedClass (r.move P L rho)
  apply Quot.sound
  refine ⟨rho.val.hom d⁻¹,fun g => ?_⟩
  change rho.val.hom (r.deck g) =
    (rho.val.hom d⁻¹)⁻¹ * rho.val.hom ((r.atDeckLift d).deck g) * rho.val.hom d⁻¹
  have hd : (r.atDeckLift d).deck g = d⁻¹ * r.deck g * d := by
    simp only [atDeckLift,MulEquiv.trans_apply,MulAut.conj_apply,inv_inv]
  rw [hd,map_mul,map_mul,map_inv,inv_inv]
  group

/-- The unchanged common cuff is read in the original marked charts
from equality of the downstairs geometric traces alone. -/
theorem original_bordered_common_cuff_trace_chart_covariance
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D E : ReferencePants R P g} {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : BorderedWP.ClassicalFNCoordinates D L)
    (C₁ : BorderedWP.ClassicalFNCoordinates E (L ∘ σ))
    (r : PeripheralRelabelling P σ) (i j : Fin (pantsDimension g n))
    (hTrace : (projection R.val ∘ r.lift) '' axisWall (E.axis j) = curveTrace (D.axis i)) :
    let H := (C₀.chart.symm.trans (r.markedHomeomorph P L)).trans C₁.chart
    (∀ p : PositiveFNDomain g n, (H p).val.1 j = p.val.1 i) ∧
    (∀ (p : PositiveFNDomain g n) (t : ℝ),
      H (borderedFNTwistCoordinate i p t) = borderedFNTwistCoordinate j (H p) t) := by
  obtain ⟨d,s,hs,hDeck,hWall⟩ := original_marked_cuff_wall_transport_of_trace
    R.val l (E.axis j) (D.axis i) (E.simple j) (D.simple i)
    r.lift r.deck r.lift_equivariant hTrace
  let r' := r.atDeckLift d
  have hd : r'.deck (E.axis j).deck = (D.axis i).deck^s := by
    simp only [r',PeripheralRelabelling.atDeckLift,MulEquiv.trans_apply,MulAut.conj_apply,inv_inv,hDeck]
    group
  have hw : r'.lift '' axisWall (E.axis j) = axisWall (D.axis i) := by
    change (fun z => (d : PSL2)⁻¹ • r.lift z) '' axisWall (E.axis j) = _
    rw [←image_image,hWall,image_image]
    simp only [inv_smul_smul,image_id']
  have h := original_bordered_common_actual_cuff_chart_covariance C₀ C₁ r' i j hw s hs hd
  dsimp only at h ⊢
  simpa only [r',r.atDeckLift_markedHomeomorph d L] using h

/-- An oriented marking carrying the literal original cuff traces to
each other preserves the original full marked FN product measure. -/
theorem original_bordered_markedFNMeasure_preserved_of_common_cuff_traces
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D E : ReferencePants R P g} {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : BorderedWP.ClassicalFNCoordinates D L)
    (C₁ : BorderedWP.ClassicalFNCoordinates E (L ∘ σ))
    (r : PeripheralRelabelling P σ) (e : Equiv.Perm (Fin (pantsDimension g n)))
    (hTrace : ∀ j, (projection R.val ∘ r.lift) '' axisWall (E.axis j) = curveTrace (D.axis (e j))) :
    MeasurePreserving (r.markedHomeomorph P L)
      (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₁) := by
  apply bordered_markedFNMeasure_preserved_of_coordinateMeasure_preserving C₀ C₁
  refine positiveCoordinateMeasure_preserved_of_signed_common_cuffs
    _ e (fun _ => 1) (fun _ => Or.inl rfl) ?_ ?_
  · intro p
    funext j
    exact (original_bordered_common_cuff_trace_chart_covariance
      l C₀ C₁ r (e j) j (hTrace j)).1 p
  · intro p i t
    have h := (original_bordered_common_cuff_trace_chart_covariance
      l C₀ C₁ r (e (e.symm i)) (e.symm i) (hTrace (e.symm i))).2 p t
    rw [e.apply_symm_apply] at h
    simpa only [one_mul] using h

#print axioms PeripheralRelabelling.atDeckLift
#print axioms PeripheralRelabelling.atDeckLift_markedHomeomorph
#print axioms original_bordered_common_cuff_trace_chart_covariance
#print axioms original_bordered_markedFNMeasure_preserved_of_common_cuff_traces

end WP.V5.BoundaryRelabelProposal
