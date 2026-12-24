import Papers.WP.Proof.Geometry.ProperSupportReconstruction.SupportCarrier

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped Topology Classical
namespace WP.V5.MeasuredGeometry.ProperGPSupport

 theorem support_map_isometry {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    [CompleteSpace X] [SecondCountableTopology X] (mu : Measure X)
    (f : X → Y) (hf : Isometry f) : (mu.map f).support = f '' mu.support := by
  have he := hf.isClosedEmbedding.measurableEmbedding
  apply subset_antisymm
  · have hc : IsClosed (f '' mu.support) := hf.isClosedEmbedding.isClosedMap _ mu.isClosed_support
    apply Measure.support_subset_of_isClosed hc
    change (mu.map f) (f '' mu.support)ᶜ = 0
    rw [he.map_apply, preimage_compl, preimage_image_eq _ hf.injective]
    exact mu.measure_compl_support
  · rintro _ ⟨x,hx,rfl⟩
    apply (Measure.mem_support_iff_forall _).mpr
    intro U hU
    rw [he.map_apply]
    exact (Measure.mem_support_iff_forall x).mp hx _
      (hf.continuous.continuousAt.preimage_mem_nhds hU)

/-- An actual root-preserving isometric measure embedding identifies the
root-augmented supports, even when the target retains extra null geometry. -/
theorem support_isometry_of_measured_embedding (X Y : ProperPointedMeasured)
    (f : X → Y) (hf : Isometry f) (hroot : f X.root = Y.root)
    (hm : X.measure.map f = Y.measure) :
    RootedSupportIsometry X.toPointedMeasured Y.toPointedMeasured := by
  have hs : f '' rootedSupport X.toPointedMeasured = rootedSupport Y.toPointedMeasured := by
    rw [rootedSupport, rootedSupport, ← hm, support_map_isometry X.measure f hf]
    simp only [image_union, image_singleton, hroot]
  let g : rootedSupport X.toPointedMeasured → rootedSupport Y.toPointedMeasured := fun a =>
    ⟨f a.val, hs ▸ mem_image_of_mem f a.property⟩
  have hginj : Function.Injective g := by
    intro a b hab
    exact Subtype.ext (hf.injective (congrArg Subtype.val hab))
  have hgsurj : Function.Surjective g := by
    intro b
    obtain ⟨a,ha,hab⟩ := hs.ge b.property
    exact ⟨⟨a,ha⟩,Subtype.ext hab⟩
  let E : rootedSupport X.toPointedMeasured ≃ᵢ rootedSupport Y.toPointedMeasured :=
    { toEquiv := Equiv.ofBijective g ⟨hginj,hgsurj⟩
      isometry_toFun := fun a b => hf a.val b.val }
  refine ⟨E,Subtype.ext hroot,?_⟩
  change (X.measure.comap (Subtype.val : rootedSupport X.toPointedMeasured → X)).map
      (E : rootedSupport X.toPointedMeasured → rootedSupport Y.toPointedMeasured) =
    Y.measure.comap (Subtype.val : rootedSupport Y.toPointedMeasured → Y)
  apply (MeasurableEmbedding.subtype_coe (rootedSupport_isClosed Y.toPointedMeasured).measurableSet).map_injective
  rw [Measure.map_map measurable_subtype_coe E.continuous.measurable]
  have hcomp : (Subtype.val : rootedSupport Y.toPointedMeasured → Y) ∘ E =
      f ∘ (Subtype.val : rootedSupport X.toPointedMeasured → X) := rfl
  rw [hcomp, ← Measure.map_map hf.continuous.measurable measurable_subtype_coe,
    map_comap_subtype_coe (rootedSupport_isClosed X.toPointedMeasured).measurableSet,
    map_comap_subtype_coe (rootedSupport_isClosed Y.toPointedMeasured).measurableSet]
  have hx : ∀ᵐ x ∂X.measure, x ∈ rootedSupport X.toPointedMeasured := by
    have ha : ∀ᵐ x ∂X.measure, x ∈ X.measure.support := X.measure.support_mem_ae
    exact ha.mono fun _ h => Or.inl h
  have hy : ∀ᵐ y ∂Y.measure, y ∈ rootedSupport Y.toPointedMeasured := by
    have ha : ∀ᵐ y ∂Y.measure, y ∈ Y.measure.support := Y.measure.support_mem_ae
    exact ha.mono fun _ h => Or.inl h
  rw [Measure.restrict_eq_self_of_ae_mem hx, Measure.restrict_eq_self_of_ae_mem hy, hm]

end WP.V5.MeasuredGeometry.ProperGPSupport
