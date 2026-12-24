import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.Charts
import Papers.WP.Proof.Geometry.ActualCoreHalfPlaneAtlas
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section
open Set Topology
open scoped Manifold

namespace WP.V5.Local.ConformalWitness.EmbeddedHalfBoundary

open WP.V5.Stage1.CollarInjectivity WP.Geometry.HyperbolicCusps

universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace (ℝ × ℝ) X]

/-- A continuous injection from a genuine open surface into the half-plane
cannot meet its zero normal line. This is an OWN use of existing planar IoD. -/
theorem normal_pos_of_injective (f : X → EuclideanHalfSpace 2)
    (hf : Continuous f) (hinj : Function.Injective f) (x : X) :
    0 < (f x).val 0 := by
  let g : X → ℝ × ℝ := fun p => ((f p).val 0, (f p).val 1)
  have hg : Continuous g := by
    exact ((EuclideanSpace.proj 0).continuous.comp (continuous_subtype_val.comp hf)).prodMk
      ((EuclideanSpace.proj 1).continuous.comp (continuous_subtype_val.comp hf))
  have hgi : Function.Injective g := by
    intro a b hab
    apply hinj
    apply Subtype.ext
    ext i
    fin_cases i
    · exact congrArg Prod.fst hab
    · exact congrArg Prod.snd hab
  have ho : IsOpen (range g) := by
    simpa only [image_univ] using charted_isOpenMap g hg hgi univ isOpen_univ
  have hO : IsOpen (Prod.fst '' range g) := isOpenMap_fst _ ho
  have hs : Prod.fst '' range g ⊆ Ici (0 : ℝ) := by
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact (f p).property
  have hx : (f x).val 0 ∈ interior (Ici (0 : ℝ)) :=
    interior_maximal hs hO ⟨g x, mem_range_self x, rfl⟩
  simpa only [interior_Ici, mem_Ioi] using hx

/-- The exp/log chart covers EVERY strictly positive normal point. -/
theorem mem_range_complexHalfPlaneInterior (v : EuclideanHalfSpace 2)
    (hv : 0 < v.val 0) : v ∈ range complexHalfPlaneInterior := by
  refine ⟨⟨Real.log (v.val 0), v.val 1⟩, ?_⟩
  apply Subtype.ext
  ext i
  fin_cases i
  · change Real.exp (Real.log (v.val 0)) = v.val 0
    exact Real.exp_log hv
  · rfl

/-- Every point with positive normal in a real half-chart of the SAME K
is in the actual ambient interior. No compatibility or frontier is assumed. -/
theorem interior_of_halfChart_normal_pos (K : Set X)
    (e : OpenPartialHomeomorph K (EuclideanHalfSpace 2))
    (p : K) (hp : p ∈ e.source) (hn : 0 < (e p).val 0) :
    p.val ∈ interior K := by
  let : ChartedSpace (ℝ × ℝ) ℂ := Complex.equivRealProdCLM.toHomeomorph.symm.chartedSpace
  let U : TopologicalSpace.Opens ℂ :=
    ⟨complexHalfPlaneInterior ⁻¹' e.target,
      e.open_target.preimage complexHalfPlaneInterior_isOpenEmbedding.continuous⟩
  let F : U → e.target := fun z => ⟨complexHalfPlaneInterior z.val, z.property⟩
  have hF : Continuous F :=
    (complexHalfPlaneInterior_isOpenEmbedding.continuous.comp continuous_subtype_val).subtype_mk _
  have hFi : Function.Injective F := by
    intro a b hab
    exact Subtype.ext (complexHalfPlaneInterior_isOpenEmbedding.injective
      (congrArg Subtype.val hab))
  let E : e.target ≃ₜ e.source := e.symm.toHomeomorphSourceTarget
  let f : U → X := fun z => (E (F z)).val.val
  have hf : Continuous f := continuous_subtype_val.comp
    (continuous_subtype_val.comp (E.continuous.comp hF))
  have hfi : Function.Injective f :=
    Subtype.val_injective.comp (Subtype.val_injective.comp (E.injective.comp hFi))
  have ho : IsOpen (range f) := by
    simpa only [image_univ] using charted_isOpenMap f hf hfi univ isOpen_univ
  obtain ⟨z, hz⟩ := mem_range_complexHalfPlaneInterior (e p) hn
  have hzt : complexHalfPlaneInterior z ∈ e.target := hz.symm ▸ e.map_source hp
  have he : f ⟨z, hzt⟩ = p.val := by
    change (e.symm (complexHalfPlaneInterior z)).val = p.val
    rw [hz, e.left_inv hp]
  have hsub : range f ⊆ K := by
    rintro _ ⟨z, rfl⟩
    exact (E (F z)).val.property
  exact interior_maximal hsub ho ⟨⟨z, hzt⟩, he⟩

/-- Ambient interior points have positive normal in ANY actual half-chart.
The map is restricted to the true open source before applying planar IoD. -/
theorem halfChart_normal_pos_of_interior (K : Set X)
    (e : OpenPartialHomeomorph K (EuclideanHalfSpace 2))
    (p : K) (hp : p ∈ e.source) (hi : p.val ∈ interior K) :
    0 < (e p).val 0 := by
  let V : Set X := interior K ∩ (Subtype.val '' e.source)
  have hV : IsOpen V := by
    obtain ⟨O, hO, heO⟩ := isOpen_induced_iff.mp e.open_source
    have hVO : V = interior K ∩ O := by
      ext x
      constructor
      · rintro ⟨hx, ⟨y, hy, rfl⟩⟩
        exact ⟨hx, by simpa only [← heO, mem_preimage] using hy⟩
      · intro hx
        refine ⟨hx.1, ⟨⟨x, interior_subset hx.1⟩, ?_, rfl⟩⟩
        simpa only [← heO, mem_preimage] using hx.2
    rw [hVO]
    exact isOpen_interior.inter hO
  let U : TopologicalSpace.Opens X := ⟨V, hV⟩
  let F : U → e.source := fun z =>
    ⟨⟨z.val, interior_subset z.property.1⟩, by
      obtain ⟨y, hy, he⟩ := z.property.2
      exact (Subtype.ext he : y = ⟨z.val, interior_subset z.property.1⟩) ▸ hy⟩
  have hF : Continuous F := (continuous_subtype_val.subtype_mk _).subtype_mk _
  have hFi : Function.Injective F := by
    intro a b hab
    exact Subtype.ext (congrArg (fun z : e.source => z.val.val) hab)
  let f : U → EuclideanHalfSpace 2 := fun z => e (F z).val
  have hf : Continuous f := e.isOpenEmbedding_restrict.continuous.comp hF
  have hfi : Function.Injective f := e.isOpenEmbedding_restrict.injective.comp hFi
  exact normal_pos_of_injective f hf hfi ⟨p.val, hi, p, hp, rfl⟩

end WP.V5.Local.ConformalWitness.EmbeddedHalfBoundary
