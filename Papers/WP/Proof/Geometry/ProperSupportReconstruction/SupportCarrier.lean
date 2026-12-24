import Papers.WP.Proof.Geometry.V5PointedMeasured

noncomputable section
set_option autoImplicit false
open Set Metric Filter MeasureTheory
open scoped NNReal Topology Classical
namespace WP.V5.MeasuredGeometry.ProperGPSupport

 theorem rootedSupport_isClosed (X : PointedMeasured) : IsClosed (rootedSupport X) :=
  X.measure.isClosed_support.union isClosed_singleton

/-- The actual closed support together with the original marked root, with
its original comap measure. No full-support or root-support premise is added. -/
def supportCarrier (X : ProperPointedMeasured) : ProperPointedMeasured where
  toPointedMeasured :=
    { Carrier := rootedSupport X.toPointedMeasured
      metric := inferInstance
      measurable := inferInstance
      borel := inferInstance
      root := ⟨X.root, Or.inr rfl⟩
      measure := X.measure.comap (Subtype.val : rootedSupport X.toPointedMeasured → X) }
  proper := ProperSpace.of_isClosed (rootedSupport_isClosed X.toPointedMeasured)
  locallyFinite := by
    let : ProperSpace (rootedSupport X.toPointedMeasured) :=
      ProperSpace.of_isClosed (rootedSupport_isClosed X.toPointedMeasured)
    let : IsFiniteMeasureOnCompacts
        (X.measure.comap (Subtype.val : rootedSupport X.toPointedMeasured → X)) :=
      IsFiniteMeasureOnCompacts.comap' X.measure continuous_subtype_val
        (MeasurableEmbedding.subtype_coe (rootedSupport_isClosed X.toPointedMeasured).measurableSet)
    exact inferInstance

 theorem supportCarrier_measure_map (X : ProperPointedMeasured) :
    (supportCarrier X).measure.map (Subtype.val : rootedSupport X.toPointedMeasured → X) = X.measure := by
  change (X.measure.comap (Subtype.val : rootedSupport X.toPointedMeasured → X)).map Subtype.val = _
  rw [map_comap_subtype_coe (rootedSupport_isClosed X.toPointedMeasured).measurableSet]
  apply Measure.restrict_eq_self_of_ae_mem
  have ha : ∀ᵐ x ∂X.measure, x ∈ X.measure.support := X.measure.support_mem_ae
  exact ha.mono fun _ hx => Or.inl hx

 theorem supportCarrier_measured_iff (X Y : ProperPointedMeasured) :
    RootedMeasuredIsometry (supportCarrier X).toPointedMeasured (supportCarrier Y).toPointedMeasured ↔
      RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured := Iff.rfl

 theorem subtype_support_val {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (mu : Measure X) (s : Set X) (hs : MeasurableSet s) (a : s)
    (ha : a ∈ (mu.comap (Subtype.val : s → X)).support) : a.val ∈ mu.support := by
  apply (Measure.mem_support_iff_forall a.val).mpr
  intro U hU
  have hp := (Measure.mem_support_iff_forall a).mp ha (Subtype.val ⁻¹' U)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
  rw [comap_subtype_coe_apply hs] at hp
  exact hp.trans_le (measure_mono (image_preimage_subset _ _))

 theorem interior_support_subtype {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (mu : Measure X) (s : Set X) (hs : MeasurableSet s) (x : X)
    (hx : x ∈ mu.support) (hxs : x ∈ interior s) :
    (⟨x,interior_subset hxs⟩ : s) ∈ (mu.comap (Subtype.val : s → X)).support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro V hV
  obtain ⟨U,hU,hUV⟩ := (mem_nhds_subtype s ⟨x,interior_subset hxs⟩ V).mp hV
  have hp : 0 < mu (U ∩ s) := (Measure.mem_support_iff_forall x).mp hx (U ∩ s)
    (inter_mem hU (mem_interior_iff_mem_nhds.mp hxs))
  rw [comap_subtype_coe_apply hs]
  apply hp.trans_le (measure_mono ?_)
  rintro y ⟨hyU,hys⟩
  exact ⟨⟨y,hys⟩,hUV hyU,rfl⟩

end WP.V5.MeasuredGeometry.ProperGPSupport
