import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.PlanarOpen
import Mathlib.Geometry.Manifold.ChartedSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace WP.V5.Stage1.CollarInjectivity
open Set _root_.Topology

/-- OWN two-dimensional chart adapter. The ordinary input is applied on
an OPEN chart subdomain; neither inverse continuity nor an embedding of f
is assumed. Every target/source chart condition is proved locally. -/
theorem charted_isOpenMap
    {X : Type u} [TopologicalSpace X] [ChartedSpace (ℝ × ℝ) X]
    {Y : Type v} [TopologicalSpace Y] [ChartedSpace (ℝ × ℝ) Y]
    (f : X → Y) (hf : Continuous f) (hinj : Function.Injective f) : IsOpenMap f := by
  intro A hA
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨x, hx, rfl⟩
  let e := chartAt (ℝ × ℝ) x
  let d := chartAt (ℝ × ℝ) (f x)
  let O : Set X := (e.source ∩ A) ∩ f ⁻¹' d.source
  have hO : IsOpen O := (e.open_source.inter hA).inter (d.open_source.preimage hf)
  have hOe : O ⊆ e.source := fun _ h => h.1.1
  have hxO : x ∈ O := ⟨⟨mem_chart_source _ x, hx⟩, mem_chart_source _ (f x)⟩
  let E : O ≃ₜ e '' O := e.toPartialHomeomorph.homeomorphOfImageSubsetSource hOe rfl
  let D : d.source ≃ₜ d.target := d.toPartialHomeomorph.toHomeomorphSourceTarget
  let F : O → d.source := fun z => ⟨f z.val, z.property.2⟩
  have hF : Continuous F := (hf.comp continuous_subtype_val).subtype_mk _
  have hFi : Function.Injective F := by
    intro a b h
    exact Subtype.ext (hinj (congrArg Subtype.val h))
  have hFo := homeomorphic_planar_isOpenMap E D
    (e.isOpen_image_of_subset_source hO hOe) F hF hFi
  have hR : IsOpen (range F) := by simpa only [image_univ] using hFo univ isOpen_univ
  have hI := d.open_source.isOpenMap_subtype_val (range F) hR
  have hEq : (Subtype.val : d.source → Y) '' range F = f '' O := by
    ext p
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨z.val, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨F ⟨z, hz⟩, mem_range_self _, rfl⟩
  have hImage : IsOpen (f '' O) := hEq ▸ hI
  exact Filter.mem_of_superset (hImage.mem_nhds ⟨x, hxO, rfl⟩)
    (image_mono (fun _ h => h.1.2))

end WP.V5.Stage1.CollarInjectivity
