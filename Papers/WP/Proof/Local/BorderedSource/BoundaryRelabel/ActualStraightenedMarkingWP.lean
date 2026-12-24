import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualGeometricMarkingPantsImage
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualStraightenedCuffMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedWPPantsMoveChain

/-! A path to the literal primitive geodesic image of a marking proves
invariance of the original marked WP measure. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.Local.BorderedSource

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

private theorem actual_straightened_marking_preserves_marked_WP
    {D E : ReferencePants R P g} (C₀ : BorderedWP.ClassicalFNCoordinates D L)
    (C₁ : MeasurablePhysicalFNCoordinates E L)
    (hMeasure : C₁.measure = BorderedWP.markedFNMeasure C₀)
    (M : GeometricMarkingGroup P) (a : M.geometricAut)
    (hWord : ∀ i, a.val (E.axis i).deck = (D.axis i).deck) :
    let B := BorderedWP.actualBorderedInversePrecompositionAction P L M
    MeasurePreserving (BorderedWP.move P L B (mappingClassOf P M a⁻¹))
      (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₀) := by
  intro B
  let ha := (M.geometric_mem a.val).mp a.property
  obtain ⟨F,hF,hAct⟩ := ha.2
  let r : PeripheralRelabelling P (Equiv.refl (Fin n)) := {
    deck := a.val
    peripheral := fun i => by
      obtain ⟨d,hd⟩ := ha.1 i
      exact ⟨d,Or.inl hd⟩
    lift := F
    lift_isotopy := hF
    lift_equivariant := hAct }
  have h := actual_geometric_marking_preserves_straightened_cuff_measure (.ofClassical C₀) C₁ r
    (Equiv.refl (Fin (pantsDimension g n))) hWord
  have he : BorderedWP.move P L B (mappingClassOf P M a⁻¹) = r.markedHomeomorph P L := by
    funext q
    obtain ⟨ρ,rfl⟩ := Quot.exists_rep q
    change B.action.smul (mappingClassOf P M a⁻¹) (BorderedWP.toMarkedClass ρ) = _
    rw [B.on_representatives]
    apply congrArg BorderedWP.toMarkedClass
    apply Subtype.ext
    rfl
  rw [he]
  simpa only [MeasurablePhysicalFNCoordinates.measure_ofClassical, hMeasure] using h

/-- It suffices to connect the original measured chart to the actual
primitive geodesic image of every geometric change of marking. -/
theorem actual_marked_WP_invariant_of_straightened_pants_paths
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {D : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates D L)
    (M : GeometricMarkingGroup P)
    (hPaths : ∀ (a : M.geometricAut) (E : ReferencePants R P g),
      (∀ i, (E.axis i).deck = a.val (D.axis i).deck) →
      ∃ C : MeasurablePhysicalFNCoordinates E L,
        Relation.ReflTransGen OriginalMarkedPantsMeasureMove ⟨D, .ofClassical F⟩ ⟨E, C⟩) :
    ∀ a : MappingClass P M, MeasurePreserving
      (BorderedWP.move P L (BorderedWP.actualBorderedInversePrecompositionAction P L M) a)
      (BorderedWP.markedFNMeasure F) (BorderedWP.markedFNMeasure F) := by
  let : M.inner.Normal := M.inner_normal
  intro a
  have hSurj : Function.Surjective (mappingClassOf P M) := QuotientGroup.mk'_surjective M.inner
  obtain ⟨b,rfl⟩ := hSurj a
  have hb := (M.geometric_mem b.val).mp b.property
  obtain ⟨E,hE⟩ := exists_actual_geometric_marking_pants_image l D b.val hb
  obtain ⟨C,hPath⟩ := hPaths b E hE
  have hF := (actual_marked_pants_path_preserves_measure l hPath).symm
  have hWord (i : Fin (pantsDimension g n)) :
      (b⁻¹ : M.geometricAut).val (E.axis i).deck = (D.axis i).deck := by
    rw [hE]
    exact b.val.symm_apply_apply _
  simpa only [inv_inv] using actual_straightened_marking_preserves_marked_WP F C hF M b⁻¹ hWord


/-- Consecutive original charts may differ by a physical elementary move
or by a permutation and a new choice of lifts of the same cuff traces. -/
def OriginalUnorderedPantsMeasureMove (C₀ C₁ : OriginalMarkedPantsChart P g L) : Prop :=
  OriginalMarkedPantsMeasureMove C₀ C₁ ∨
    ∃ e : Equiv.Perm (Fin (pantsDimension g n)), ∀ i,
      curveTrace (C₁.1.axis i) = curveTrace (C₀.1.axis (e i))

/-- Unordered original pants paths preserve the full marked WP measure,
including the changes of representatives of the same geodesic curves. -/
theorem actual_unordered_pants_path_preserves_marked_measure
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {C₀ C₁ : OriginalMarkedPantsChart P g L}
    (h : Relation.ReflTransGen OriginalUnorderedPantsMeasureMove C₀ C₁) :
    C₀.2.measure = C₁.2.measure := by
  induction h with
  | refl => rfl
  | tail _ hStep ih =>
    apply ih.trans
    rcases hStep with hStep | ⟨e,hTrace⟩
    · exact actual_marked_pants_path_preserves_measure l (Relation.ReflTransGen.single hStep)
    · let r : PeripheralRelabelling P (Equiv.refl (Fin n)) := {
        deck := MulEquiv.refl _
        peripheral := fun i => ⟨1,Or.inl (by simp)⟩
        lift := Homeomorph.refl ℍ
        lift_isotopy := isotopicToIdentity_refl
        lift_equivariant := fun _ _ => rfl }
      obtain ⟨_,hm⟩ := actual_marking_maps_measured_cuff_chart_measure l _ _ r e hTrace
      have he : (r.markedHomeomorph P L :
          BorderedWP.MarkedClass P L → BorderedWP.MarkedClass P L) = id := by
        funext x
        obtain ⟨ρ,rfl⟩ := Quot.exists_rep x
        change BorderedWP.toMarkedClass (r.move P L ρ) = BorderedWP.toMarkedClass ρ
        apply congrArg BorderedWP.toMarkedClass
        apply Subtype.ext
        change (⟨ρ.val.hom.comp (MonoidHom.id _)⟩ : FN.Representation R) = ρ.val
        rw [MonoidHom.comp_id]
      rwa [he,Measure.map_id] at hm

/-- Connectivity of the actual unordered physical pants charts to each
primitive geometric image gives invariance under the original marking group. -/
theorem actual_marked_WP_invariant_of_unordered_pants_paths
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {D : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates D L)
    (M : GeometricMarkingGroup P)
    (hPaths : ∀ (a : M.geometricAut) (E : ReferencePants R P g),
      (∀ i, (E.axis i).deck = a.val (D.axis i).deck) →
      ∃ C : MeasurablePhysicalFNCoordinates E L,
        Relation.ReflTransGen OriginalUnorderedPantsMeasureMove ⟨D, .ofClassical F⟩ ⟨E, C⟩) :
    ∀ a : MappingClass P M, MeasurePreserving
      (BorderedWP.move P L (BorderedWP.actualBorderedInversePrecompositionAction P L M) a)
      (BorderedWP.markedFNMeasure F) (BorderedWP.markedFNMeasure F) := by
  let : M.inner.Normal := M.inner_normal
  intro a
  have hSurj : Function.Surjective (mappingClassOf P M) := QuotientGroup.mk'_surjective M.inner
  obtain ⟨b,rfl⟩ := hSurj a
  have hb := (M.geometric_mem b.val).mp b.property
  obtain ⟨E,hE⟩ := exists_actual_geometric_marking_pants_image l D b.val hb
  obtain ⟨C,hPath⟩ := hPaths b E hE
  have hF := (actual_unordered_pants_path_preserves_marked_measure l hPath).symm
  have hWord (i : Fin (pantsDimension g n)) :
      (b⁻¹ : M.geometricAut).val (E.axis i).deck = (D.axis i).deck := by
    rw [hE]
    exact b.val.symm_apply_apply _
  simpa only [inv_inv] using actual_straightened_marking_preserves_marked_WP F C hF M b⁻¹ hWord

end WP.V5.BoundaryRelabelProposal
