import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualStraightenedCuffGroups
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTransportedTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MeasuredCuffMarkingMeasure

/-! The geodesically straightened marking transports the same full
measured WP chart by its original physical cuff words. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.Local.BorderedSource

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {D E : ReferencePants R P g} {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}

set_option maxHeartbeats 1450000 in
-- Each side uses the original separating or stable-letter physical relation.
private theorem original_straightened_bordered_cuff_twist
    (r : PeripheralRelabelling P σ) (i j : Fin (pantsDimension g n))
    (hDeck : r.deck (E.axis j).deck = (D.axis i).deck) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ (ρ τ : BorderedWP.MarkedRepresentation P L) (t : ℝ),
        BorderedWP.PhysicalTwistRelation D i ρ τ t →
        ∃ η : BorderedWP.MarkedRepresentation P (L ∘ σ),
          BorderedWP.toMarkedClass η = BorderedWP.toMarkedClass (r.move P L τ) ∧
          BorderedWP.PhysicalTwistRelation E j (r.move P L ρ) η (ε*t) := by
  obtain ⟨flip,hLeft,hRight,hSep,hLetter⟩ := actual_straightened_cuff_split_transport
    (E.axis j) (D.axis i) (E.sides j) (D.sides i) (E.simple j) (D.simple i)
    r.deck hDeck.symm R.property.2 r.lift r.lift_isotopy r.lift_equivariant
  let ε : ℝ := if flip then -1 else 1
  refine ⟨ε,?_,fun ρ τ t hTwist => ?_⟩
  · cases flip <;> simp [ε]
  have hLm (d : Deck R.val) (hd : d ∈ componentStabilizer (E.axis j) (E.sides j).left) :
      r.deck d ∈ componentStabilizer (D.axis i)
        (if flip then (D.sides i).right else (D.sides i).left) :=
    hLeft ▸ ⟨d,hd,rfl⟩
  have hRm (d : Deck R.val) (hd : d ∈ componentStabilizer (E.axis j) (E.sides j).right) :
      r.deck d ∈ componentStabilizer (D.axis i)
        (if flip then (D.sides i).left else (D.sides i).right) :=
    hRight ▸ ⟨d,hd,rfl⟩
  have hWord : r.deck (E.axis j).deck = (D.axis i).deck^(1 : ℤ) := by rwa [zpow_one]
  have hTime : (if flip then -(((1 : ℤ) : ℝ)*t) else (((1 : ℤ) : ℝ)*t)) = ε*t := by
    cases flip <;> simp [ε]
  have hEta (d : PSL2) :
      ∃ eta : BorderedWP.MarkedRepresentation P (L ∘ σ),
        BorderedWP.toMarkedClass eta = BorderedWP.toMarkedClass (r.move P L τ) ∧
        eta.val = ⟨(MulAut.conj d).toMonoidHom.comp (r.move P L τ).val.hom⟩ := by
    obtain ⟨eta,hC,hH⟩ := original_bordered_postconjugated_representative (r.move P L τ) d
    refine ⟨eta,hC,?_⟩
    apply (show Injective (fun x : FN.Representation R => x.hom) from by
      rintro ⟨f⟩ ⟨g⟩ h
      exact congrArg FN.Representation.mk h)
    ext b
    exact hH b
  obtain ⟨Aframe,hA | ⟨A,hPresent,hA⟩⟩ := hTwist
  · obtain hB | ⟨B,_⟩ := E.presentation j
    · obtain ⟨Q,d,hMove⟩ := relative_separating_physical_twist_transport (D.sides i) (E.sides j)
        r.deck 1 (Or.inl rfl) hWord flip hLm hRm ρ.val τ.val Aframe t hA.2
      obtain ⟨eta,hClass,hEta⟩ := hEta d
      refine ⟨eta,hClass,Q,Or.inl ⟨hB,?_⟩⟩
      rw [hEta]
      exact hTime ▸ hMove
    · exact ((hSep.mpr hA.1.1) B.stableLetter B.sideImage).elim
  · obtain hB | ⟨B,hB⟩ := E.presentation j
    · exact ((hSep.mp hB.1) A.stableLetter A.sideImage).elim
    · obtain ⟨Q,d,hMove⟩ := relative_nonseparating_physical_twist_transport A B
        r.deck.toMonoidHom 1 (Or.inl rfl) hWord flip hLm (hLetter B A) ρ.val τ.val Aframe t hA
      obtain ⟨eta,hClass,hEta⟩ := hEta d
      refine ⟨eta,hClass,Q,Or.inr ⟨B,hB,?_⟩⟩
      rw [hEta]
      exact hTime ▸ hMove

set_option maxHeartbeats 1400000 in
-- The two measurable coordinate charts are identified on every original representative.
/-- Any actual marking with the literal corresponding primitive cuff
words transports the full measured WP chart under geodesic straightening. -/
theorem actual_geometric_marking_preserves_straightened_cuff_measure
    (C₀ : MeasurablePhysicalFNCoordinates D L)
    (C₁ : MeasurablePhysicalFNCoordinates E (L ∘ σ))
    (r : PeripheralRelabelling P σ) (e : Equiv.Perm (Fin (pantsDimension g n)))
    (hWord : ∀ j, r.deck (E.axis j).deck = (D.axis (e j)).deck) :
    MeasurePreserving (r.markedHomeomorph P L) C₀.measure C₁.measure := by
  let H := (C₀.chart.symm.trans (r.markedHomeomorph P L).toMeasurableEquiv).trans C₁.chart
  choose ε hε hTwist using fun j => original_straightened_bordered_cuff_twist
    (D := D) (E := E) (L := L) r (e j) j (hWord j)
  have hRead (ρ : BorderedWP.MarkedRepresentation P L) :
      H (C₀.chart (BorderedWP.toMarkedClass ρ)) =
        C₁.chart (BorderedWP.toMarkedClass (r.move P L ρ)) := by
    change C₁.chart (r.markedHomeomorph P L
      (C₀.chart.symm (C₀.chart (BorderedWP.toMarkedClass ρ)))) = _
    rw [C₀.chart.symm_apply_apply]
    rfl
  have hRep (p : PositiveFNDomain g n) :
      ∃ ρ : BorderedWP.MarkedRepresentation P L, C₀.chart (BorderedWP.toMarkedClass ρ) = p := by
    obtain ⟨ρ,hρ⟩ := Quot.exists_rep (C₀.chart.symm p)
    exact ⟨ρ,(congrArg C₀.chart hρ).trans (C₀.chart.apply_symm_apply p)⟩
  have hH : MeasurePreserving H (positiveCoordinateMeasure g n)
      (positiveCoordinateMeasure g n) := by
    refine positiveCoordinateMeasure_preserved_of_signed_measurable_cuffs H e ε hε ?_ ?_
    · intro p
      obtain ⟨ρ,rfl⟩ := hRep p
      funext j
      rw [hRead,C₁.actualLength,Function.comp_apply,C₀.actualLength]
      change physicalLength (ρ.val.hom (r.deck (E.axis j).deck)) = _
      rw [hWord]
    · intro p i t
      obtain ⟨ρ,rfl⟩ := hRep p
      let j := e.symm i
      have hi : e j = i := e.apply_symm_apply i
      obtain ⟨τ,hT⟩ := C₀.physicalTwists ρ (e j) t
      obtain ⟨η,hClass,hEta⟩ := hTwist j ρ τ t hT
      rw [←hi,←C₀.actualTwist _ _ _ _ hT,hRead,hRead,←hClass,C₁.actualTwist _ _ _ _ hEta]
      simp only [Equiv.symm_apply_apply]
  refine ⟨(r.markedHomeomorph P L).continuous.measurable,?_⟩
  have hComp : (C₁.chart.symm : PositiveFNDomain g n → BorderedWP.MarkedClass P (L ∘ σ)) ∘ H =
      (r.markedHomeomorph P L) ∘ C₀.chart.symm := by
    funext p
    change C₁.chart.symm (C₁.chart (r.markedHomeomorph P L (C₀.chart.symm p))) = _
    exact C₁.chart.symm_apply_apply _
  rw [MeasurablePhysicalFNCoordinates.measure,MeasurablePhysicalFNCoordinates.measure,
    Measure.map_map (r.markedHomeomorph P L).continuous.measurable C₀.chart.symm.measurable,
    ←hComp,←Measure.map_map C₁.chart.symm.measurable H.measurable,hH.map_eq]

end WP.V5.BoundaryRelabelProposal
