import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourHoledSignedProducts
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.BorderedRelabelCoordinateFibre
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourHoledAxialReciprocity

/-! The physical crossed-length formula on a real transported four-ended
pair yields reciprocal derivatives of the actual two coordinate maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedWP

private theorem physicalTwist_readout_with_side_groups
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (D : ReferencePants R P g) (i : Fin (pantsDimension g n))
    (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ)
    (hTw : BorderedWP.PhysicalTwistRelation D i rho tau t) :
    ∃ A : SL(2, ℝ), SeparatingTwistRelation (D.sides i) rho.val tau.val A t := by
  obtain ⟨A,h | h⟩ := hTw
  · exact ⟨A,h.2⟩
  · obtain ⟨S,_,hS⟩ := h
    exact ⟨A,cut_side_readout_of_nonseparatingTwistRelation S rho.val tau.val A t hS⟩

/-- The physical side relations on the relabelled slice pull back to
the corresponding actual sides of the transported axis. -/
theorem bordered_relabelling_pullback_physical_twist
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (D : ReferencePants R P g) (r : PeripheralRelabelling P σ)
    (j : Fin (pantsDimension g n)) (b : PSLAxis R.val) (E : CutSides b)
    (hB : b.deck = r.deck (D.axis j).deck)
    (hLeft : ∀ v ∈ componentStabilizer b E.left,
      r.deck.symm v ∈ componentStabilizer (D.axis j) (D.sides j).left)
    (hRight : ∀ v ∈ componentStabilizer b E.right,
      r.deck.symm v ∈ componentStabilizer (D.axis j) (D.sides j).right)
    (rho : BorderedWP.MarkedRepresentation P L)
    (tau : BorderedWP.MarkedRepresentation P (L ∘ σ))
    (t : ℝ) (hTw : BorderedWP.PhysicalTwistRelation D j (r.move P L rho) tau t) :
    ∃ A : SL(2, ℝ), SeparatingTwistRelation E rho.val (r.backMove P L tau).val A t := by
  obtain ⟨A,hA⟩ := physicalTwist_readout_with_side_groups
    D j (r.move P L rho) tau t hTw
  refine ⟨A,?_,?_,?_⟩
  · have h := hA.1
    change 0 < physicalLength (rho.val.hom (r.deck (D.axis j).deck)) ∧
      rho.val.hom (r.deck (D.axis j).deck) =
        physicalAxisTranslation A (physicalLength (rho.val.hom (r.deck (D.axis j).deck))) at h
    rw [← hB] at h
    exact h
  · intro v
    have hv := hA.2.1 ⟨r.deck.symm v.val,hLeft _ v.property⟩
    change tau.val.hom (r.deck.symm v.val) = rho.val.hom (r.deck (r.deck.symm v.val)) at hv
    rwa [r.deck.apply_symm_apply] at hv
  · intro v
    have hv := hA.2.2 ⟨r.deck.symm v.val,hRight _ v.property⟩
    change tau.val.hom (r.deck.symm v.val) = physicalAxisTranslation A t *
      rho.val.hom (r.deck (r.deck.symm v.val)) * (physicalAxisTranslation A t)⁻¹ at hv
    rwa [r.deck.apply_symm_apply] at hv

/-- The crossed-length derivatives of the two actual FN coordinate
transitions are opposite in the same physical twist normalization. -/
theorem original_bordered_relabelling_chart_crossed_length_reciprocity
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (D : ReferencePants R P g)
    (C₀ : BorderedWP.ClassicalFNCoordinates D L)
    (C₁ : BorderedWP.ClassicalFNCoordinates D (L ∘ σ))
    (r : PeripheralRelabelling P σ) (i j : Fin (pantsDimension g n))
    (rho : BorderedWP.MarkedRepresentation P L)
    (b : PSLAxis R.val) (E : CutSides b)
    (hB : b.deck = r.deck (D.axis j).deck)
    (hLeft : ∀ v ∈ componentStabilizer b E.left,
      r.deck.symm v ∈ componentStabilizer (D.axis j) (D.sides j).left)
    (hRight : ∀ v ∈ componentStabilizer b E.right,
      r.deck.symm v ∈ componentStabilizer (D.axis j) (D.sides j).right)
    (x y z : Deck R.val) (hxy : x*y = (D.axis i).deck) (hyz : y*z = b.deck)
    (hyA : y ∈ componentStabilizer (D.axis i) (D.sides i).left)
    (hzA : z ∈ componentStabilizer (D.axis i) (D.sides i).right)
    (hyB : y ∈ componentStabilizer b E.left) (hxB : x ∈ componentStabilizer b E.right) :
    let T := (C₀.chart.symm.trans (r.markedHomeomorph P L)).trans C₁.chart
    let a := C₀.chart (BorderedWP.toMarkedClass rho)
    let b₀ := T a
    ∃ d : ℝ,
      HasDerivAt (fun t : ℝ => (T (borderedFNTwistCoordinate i a t)).val.1 j) d 0 ∧
      HasDerivAt (fun t : ℝ => (T.symm (borderedFNTwistCoordinate j b₀ t)).val.1 i) (-d) 0 := by
  classical
  let rho' := r.move P L rho
  choose tau₀ hTau₀ _ using (fun t : ℝ => C₀.physicalTwists rho i t)
  choose tau₁ hTau₁ _ using (fun t : ℝ => C₁.physicalTwists rho' j t)
  have hS₀ (t : ℝ) : ∃ A : SL(2, ℝ),
      SeparatingTwistRelation (D.sides i) rho.val (tau₀ t).val A t :=
    physicalTwist_readout_with_side_groups D i rho _ t (hTau₀ t)
  have hS₁ (t : ℝ) : ∃ A : SL(2, ℝ),
      SeparatingTwistRelation E rho.val (r.backMove P L (tau₁ t)).val A t :=
    bordered_relabelling_pullback_physical_twist D r j b E hB hLeft hRight rho _ t (hTau₁ t)
  obtain ⟨P₀,hP₀⟩ := hS₀ 0
  obtain ⟨P₁,hP₁⟩ := hS₁ 0
  obtain ⟨d,hD₀,hD₁⟩ := actual_four_holed_separating_twist_length_reciprocity
    (D.sides i) E rho.val (fun t => (tau₀ t).val) (fun t => (r.backMove P L (tau₁ t)).val)
    P₀ P₁ hP₀.1 hP₁.1 hS₀ hS₁ x y z hxy hyz hyA hzA hyB hxB
  let T := (C₀.chart.symm.trans (r.markedHomeomorph P L)).trans C₁.chart
  let A := C₀.chart (BorderedWP.toMarkedClass rho)
  let B := C₁.chart (BorderedWP.toMarkedClass rho')
  have hLength₀ :
      (fun t : ℝ => (T (borderedFNTwistCoordinate i A t)).val.1 j) =
        fun t : ℝ => physicalLength ((tau₀ t).val.hom b.deck) := by
    funext t
    have hA : C₀.chart (BorderedWP.toMarkedClass (tau₀ t)) = borderedFNTwistCoordinate i A t :=
      Subtype.ext (C₀.actualTwist rho _ i t (hTau₀ t))
    rw [← hA]
    change (C₁.chart (r.markedHomeomorph P L (C₀.chart.symm
      (C₀.chart (BorderedWP.toMarkedClass (tau₀ t)))))).val.1 j = _
    rw [C₀.chart.symm_apply_apply]
    have hc := C₁.actualLength (r.move P L (tau₀ t)) j
    change (C₁.chart (r.markedHomeomorph P L (BorderedWP.toMarkedClass (tau₀ t)))).val.1 j =
      physicalLength ((tau₀ t).val.hom (r.deck (D.axis j).deck)) at hc
    rwa [←hB] at hc
  have hLength₁ :
      (fun t : ℝ => (T.symm (borderedFNTwistCoordinate j B t)).val.1 i) =
        fun t : ℝ => physicalLength ((r.backMove P L (tau₁ t)).val.hom (D.axis i).deck) := by
    funext t
    have hB' : C₁.chart (BorderedWP.toMarkedClass (tau₁ t)) = borderedFNTwistCoordinate j B t :=
      Subtype.ext (C₁.actualTwist rho' _ j t (hTau₁ t))
    rw [← hB']
    change (C₀.chart ((r.markedHomeomorph P L).symm (C₁.chart.symm
      (C₁.chart (BorderedWP.toMarkedClass (tau₁ t)))))).val.1 i = _
    rw [C₁.chart.symm_apply_apply]
    exact C₀.actualLength (r.backMove P L (tau₁ t)) i
  have hTB : T A = B := by
    change C₁.chart (r.markedHomeomorph P L (C₀.chart.symm
      (C₀.chart (BorderedWP.toMarkedClass rho)))) = B
    rw [C₀.chart.symm_apply_apply]
    rfl
  change ∃ d : ℝ, HasDerivAt (fun t : ℝ => (T (borderedFNTwistCoordinate i A t)).val.1 j) d 0 ∧
    HasDerivAt (fun t : ℝ => (T.symm (borderedFNTwistCoordinate j (T A) t)).val.1 i) (-d) 0
  rw [hTB,hLength₀,hLength₁]
  exact ⟨d,hD₀,hD₁⟩

/-- The absolute derivative identity is read in the actual charts of
two possibly different reference cuts, with either period orientation. -/
theorem original_bordered_relabelling_chart_signed_crossed_length_absolute_reciprocity
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (D₀ D₁ : ReferencePants R P g)
    (C₀ : BorderedWP.ClassicalFNCoordinates D₀ L)
    (C₁ : BorderedWP.ClassicalFNCoordinates D₁ (L ∘ σ))
    (r : PeripheralRelabelling P σ) (i j : Fin (pantsDimension g n))
    (rho : BorderedWP.MarkedRepresentation P L)
    (b : PSLAxis R.val) (E : CutSides b)
    (hB : b.deck = r.deck (D₁.axis j).deck)
    (hLeft : ∀ v ∈ componentStabilizer b E.left,
      r.deck.symm v ∈ componentStabilizer (D₁.axis j) (D₁.sides j).left)
    (hRight : ∀ v ∈ componentStabilizer b E.right,
      r.deck.symm v ∈ componentStabilizer (D₁.axis j) (D₁.sides j).right)
    (x y z : Deck R.val)
    (hxy : x*y = (D₀.axis i).deck ∨ x*y = (D₀.axis i).deck⁻¹)
    (hyz : y*z = b.deck ∨ y*z = b.deck⁻¹)
    (hSidesA : (y ∈ componentStabilizer (D₀.axis i) (D₀.sides i).left ∧
      z ∈ componentStabilizer (D₀.axis i) (D₀.sides i).right) ∨
      (y ∈ componentStabilizer (D₀.axis i) (D₀.sides i).right ∧
        z ∈ componentStabilizer (D₀.axis i) (D₀.sides i).left))
    (hSidesB : (y ∈ componentStabilizer b E.left ∧ x ∈ componentStabilizer b E.right) ∨
      (y ∈ componentStabilizer b E.right ∧ x ∈ componentStabilizer b E.left)) :
    let T := (C₀.chart.symm.trans (r.markedHomeomorph P L)).trans C₁.chart
    let a := C₀.chart (BorderedWP.toMarkedClass rho)
    let b₀ := T a
    ∃ d₀ d₁ : ℝ,
      HasDerivAt (fun t : ℝ => (T (borderedFNTwistCoordinate i a t)).val.1 j) d₀ 0 ∧
      HasDerivAt (fun t : ℝ => (T.symm (borderedFNTwistCoordinate j b₀ t)).val.1 i) d₁ 0 ∧
      |d₀| = |d₁| := by
  classical
  let rho' := r.move P L rho
  choose tau₀ hTau₀ _ using (fun t : ℝ => C₀.physicalTwists rho i t)
  choose tau₁ hTau₁ _ using (fun t : ℝ => C₁.physicalTwists rho' j t)
  have hS₀ (t : ℝ) : ∃ A : SL(2, ℝ),
      SeparatingTwistRelation (D₀.sides i) rho.val (tau₀ t).val A t :=
    physicalTwist_readout_with_side_groups D₀ i rho _ t (hTau₀ t)
  have hS₁ (t : ℝ) : ∃ A : SL(2, ℝ),
      SeparatingTwistRelation E rho.val (r.backMove P L (tau₁ t)).val A t :=
    bordered_relabelling_pullback_physical_twist D₁ r j b E hB hLeft hRight rho _ t (hTau₁ t)
  obtain ⟨P₀,hP₀⟩ := hS₀ 0
  obtain ⟨P₁,hP₁⟩ := hS₁ 0
  obtain ⟨d₀,d₁,hD₀,hD₁,hAbs⟩ := actual_four_holed_signed_period_twist_length_absolute_reciprocity
    (D₀.sides i) E rho.val (fun t => (tau₀ t).val) (fun t => (r.backMove P L (tau₁ t)).val)
    P₀ P₁ hP₀.1 hP₁.1 hS₀ hS₁ x y z hxy hyz hSidesA hSidesB
  let T := (C₀.chart.symm.trans (r.markedHomeomorph P L)).trans C₁.chart
  let A := C₀.chart (BorderedWP.toMarkedClass rho)
  let B := C₁.chart (BorderedWP.toMarkedClass rho')
  have hLength₀ :
      (fun t : ℝ => (T (borderedFNTwistCoordinate i A t)).val.1 j) =
        fun t : ℝ => physicalLength ((tau₀ t).val.hom b.deck) := by
    funext t
    have hA : C₀.chart (BorderedWP.toMarkedClass (tau₀ t)) = borderedFNTwistCoordinate i A t :=
      Subtype.ext (C₀.actualTwist rho _ i t (hTau₀ t))
    rw [← hA]
    change (C₁.chart (r.markedHomeomorph P L (C₀.chart.symm
      (C₀.chart (BorderedWP.toMarkedClass (tau₀ t)))))).val.1 j = _
    rw [C₀.chart.symm_apply_apply]
    have hc := C₁.actualLength (r.move P L (tau₀ t)) j
    change (C₁.chart (r.markedHomeomorph P L (BorderedWP.toMarkedClass (tau₀ t)))).val.1 j =
      physicalLength ((tau₀ t).val.hom (r.deck (D₁.axis j).deck)) at hc
    rwa [←hB] at hc
  have hLength₁ :
      (fun t : ℝ => (T.symm (borderedFNTwistCoordinate j B t)).val.1 i) =
        fun t : ℝ => physicalLength ((r.backMove P L (tau₁ t)).val.hom (D₀.axis i).deck) := by
    funext t
    have hB' : C₁.chart (BorderedWP.toMarkedClass (tau₁ t)) = borderedFNTwistCoordinate j B t :=
      Subtype.ext (C₁.actualTwist rho' _ j t (hTau₁ t))
    rw [← hB']
    change (C₀.chart ((r.markedHomeomorph P L).symm (C₁.chart.symm
      (C₁.chart (BorderedWP.toMarkedClass (tau₁ t)))))).val.1 i = _
    rw [C₁.chart.symm_apply_apply]
    exact C₀.actualLength (r.backMove P L (tau₁ t)) i
  have hTB : T A = B := by
    change C₁.chart (r.markedHomeomorph P L (C₀.chart.symm
      (C₀.chart (BorderedWP.toMarkedClass rho)))) = B
    rw [C₀.chart.symm_apply_apply]
    rfl
  change ∃ d₀ d₁ : ℝ, HasDerivAt (fun t : ℝ => (T (borderedFNTwistCoordinate i A t)).val.1 j) d₀ 0 ∧
    HasDerivAt (fun t : ℝ => (T.symm (borderedFNTwistCoordinate j (T A) t)).val.1 i) d₁ 0 ∧
    |d₀| = |d₁|
  rw [hTB,hLength₀,hLength₁]
  exact ⟨d₀,d₁,hD₀,hD₁,hAbs⟩

#print axioms original_bordered_relabelling_chart_signed_crossed_length_absolute_reciprocity
#print axioms original_bordered_relabelling_chart_crossed_length_reciprocity

end WP.V5.BoundaryRelabelProposal
