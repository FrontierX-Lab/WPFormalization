import Papers.WP.Proof.Geometry.MeasuredTopologyDefinitions

/-! Own relation laws on the original metric-measure objects. No distance-zero
or reconstruction assertion is used as a premise. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.MeasuredGeometry.ProperZero
open Set MeasureTheory

private theorem inverse_map {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ᵢ Y) (mu : Measure X) (nu : Measure Y) (h : mu.map e = nu) :
    nu.map e.symm = mu := by
  rw [← h, Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
  have hc : (e.symm ∘ e) = id := by
    funext x
    exact e.symm_apply_apply x
  rw [hc, Measure.map_id]

 theorem measured_refl (X : PointedMeasured) : RootedMeasuredIsometry X X := by
  exact ⟨IsometryEquiv.refl _, rfl, (Measure.map_id (μ := X.measure))⟩

 theorem measured_symm {X Y : PointedMeasured} (h : RootedMeasuredIsometry X Y) :
    RootedMeasuredIsometry Y X := by
  obtain ⟨e, he, hm⟩ := h
  refine ⟨e.symm, ?_, inverse_map e X.measure Y.measure hm⟩
  rw [← he, e.symm_apply_apply]

 theorem measured_trans {X Y Z : PointedMeasured} (h : RootedMeasuredIsometry X Y)
    (k : RootedMeasuredIsometry Y Z) : RootedMeasuredIsometry X Z := by
  obtain ⟨e, he, hm⟩ := h
  obtain ⟨f, hf, hn⟩ := k
  refine ⟨e.trans f, ?_, ?_⟩
  · change f (e X.root) = Z.root
    rw [he, hf]
  · change X.measure.map (f ∘ e) = Z.measure
    rw [← Measure.map_map f.continuous.measurable e.continuous.measurable, hm, hn]

 theorem support_refl (X : PointedMeasured) : RootedSupportIsometry X X := by
  exact ⟨IsometryEquiv.refl _, rfl, Measure.map_id⟩

 theorem support_symm {X Y : PointedMeasured} (h : RootedSupportIsometry X Y) :
    RootedSupportIsometry Y X := by
  obtain ⟨e, he, hm⟩ := h
  refine ⟨e.symm, ?_, inverse_map e _ _ hm⟩
  rw [← he, e.symm_apply_apply]

 theorem support_trans {X Y Z : PointedMeasured} (h : RootedSupportIsometry X Y)
    (k : RootedSupportIsometry Y Z) : RootedSupportIsometry X Z := by
  obtain ⟨e, he, hm⟩ := h
  obtain ⟨f, hf, hn⟩ := k
  refine ⟨e.trans f, ?_, ?_⟩
  · change f (e ⟨X.root, Or.inr rfl⟩) = ⟨Z.root, Or.inr rfl⟩
    rw [he, hf]
  · change (X.measure.comap (Subtype.val : rootedSupport X → X)).map (f ∘ e) = _
    rw [← Measure.map_map f.continuous.measurable e.continuous.measurable, hm, hn]

 theorem proper_measured_relation_equivalence : Equivalence
    (fun X Y : ProperPointedMeasured => RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) :=
  ⟨fun X => measured_refl X.toPointedMeasured, fun h => measured_symm h,
    fun h k => measured_trans h k⟩

 theorem proper_support_relation_equivalence : Equivalence
    (fun X Y : ProperPointedMeasured => RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured) :=
  ⟨fun X => support_refl X.toPointedMeasured, fun h => support_symm h,
    fun h k => support_trans h k⟩

/-- This equality bridge is intrinsic to the original equivalence relation.
It neither assumes nor proves the remaining integral-distance reconstruction. -/
 theorem proper_quotient_relation_bridges (X Y : ProperPointedMeasured) :
    (toProperGHP X = toProperGHP Y ↔ RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured) ∧
    (toProperGP X = toProperGP Y ↔ RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured) := by
  exact ⟨Quot.eq.trans proper_measured_relation_equivalence.eqvGen_iff,
    Quot.eq.trans proper_support_relation_equivalence.eqvGen_iff⟩

end WP.V5.MeasuredGeometry.ProperZero
