import Papers.WP.Proof.RandomGeometry.V5BCNative.CellMeasurable.AnglePredicates

/-! The actual strict finite cells and whole literal blob-cell predicates
are measurable, including all fixed finite graph/interior/cut clauses. -/
noncomputable section
open MeasureTheory Set
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem measurableSet_strictAdmissible_joint (s : Shape) :
    MeasurableSet {q : ℝ × Coordinates s | StrictAdmissible q.1 s q.2} := by
  induction s with
  | nil =>
    exact (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)
  | node u l r hl hr =>
    cases u
    have ha : Measurable (fun q : ℝ × Coordinates (.node () l r) => (firstAngles l r q.2).1) :=
      ((WP.V5.BC.measurable_firstAngles l r).comp measurable_snd).fst
    have hb : Measurable (fun q : ℝ × Coordinates (.node () l r) => (firstAngles l r q.2).2) :=
      ((WP.V5.BC.measurable_firstAngles l r).comp measurable_snd).snd
    have hL := hl.preimage (ha.prodMk ((WP.V5.BC.measurable_leftCoordinates l r).comp measurable_snd))
    have hR := hr.preimage (hb.prodMk ((WP.V5.BC.measurable_rightCoordinates l r).comp measurable_snd))
    exact (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        ((measurableSet_lt measurable_const ha).inter
          ((measurableSet_lt measurable_const hb).inter
            ((measurableSet_lt measurable_fst (ha.add hb)).inter
              ((measurableSet_lt (ha.add hb) measurable_const).inter (hL.inter hR))))))

theorem measurableSet_strictAdmissible (s : Shape) (θ : ℝ) :
    MeasurableSet {x : Coordinates s | StrictAdmissible θ s x} :=
  (measurableSet_strictAdmissible_joint s).preimage (measurable_const.prodMk measurable_id)

theorem measurableSet_patchCutRules (p : PatchShape) : MeasurableSet {x | PatchCutRules p x} := by
  apply measurableSet_setOfPred.mpr
  unfold PatchCutRules
  apply Measurable.forall
  intro v
  apply Measurable.forall
  intro w
  apply Measurable.forall
  intro j
  apply Measurable.forall
  intro k
  have hp := (measurableSet_indexed_Paired p.shape v w j k).mem
  have hc := (measurableSet_indexed_CutPair p.shape v w j k).mem
  have hII : Measurable (fun _ : Coordinates p.shape => IsInterior p v ∧ IsInterior p w) := measurable_const
  have hIB : Measurable (fun _ : Coordinates p.shape => IsInterior p v ∧ ¬ IsInterior p w) := measurable_const
  have hBI : Measurable (fun _ : Coordinates p.shape => ¬ IsInterior p v ∧ IsInterior p w) := measurable_const
  exact hp.imp ((hII.imp hc.not).and ((hIB.imp hc).and (hBI.imp hc)))

theorem measurableSet_blobPatchCell (p : PatchShape) : MeasurableSet {x | BlobPatchCell p x} := by
  change MeasurableSet {x : Coordinates p.shape |
    StrictAdmissible (patchIncomingType p) p.shape x ∧ 0 < associatedCount p ∧ PatchCutRules p x}
  exact (measurableSet_strictAdmissible p.shape (patchIncomingType p)).inter
    ((measurable_const : Measurable (fun _ : Coordinates p.shape => 0 < associatedCount p)).setOf.inter
      (measurableSet_patchCutRules p))

theorem measurableSet_blobSeedCell : MeasurableSet {d : RootBlobSeed | BlobPatchCell d.1 d.2} := by
  apply measurableSet_setOfPred.mpr
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  change Measurable (fun x : Coordinates p.shape => BlobPatchCell p x)
  exact (measurableSet_blobPatchCell p).mem

end WP.V5.Brownian.BC.CyclicReroot
