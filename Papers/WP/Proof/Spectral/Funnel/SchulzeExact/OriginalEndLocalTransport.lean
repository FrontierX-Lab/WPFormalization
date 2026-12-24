import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MeasuredEndInclusion
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.LocalMobiusTransport

/-! The measured original end inclusion has literal Möbius local
inverse charts in both directions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Stage1.IsometricTransplant

variable (H G : Subgroup SL(2,ℝ)) (hHG : H ≤ G)
  [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]

/-- The original subgroup end homeomorphism gives actual measure transport
and genuine local differential transports in both directions. -/
theorem exists_original_end_bilateral_transport (V : Set ℍ) (hOpen : IsOpen V)
    (hV : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hLift : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y) :
    let B := OrbitSurface.projection H '' V
    let C := OrbitSurface.projection G '' V
    ∃ E : B ≃ₜ C,
      (∀ x, (E x).val = SubgroupLoops.inclusion H G hHG x.val) ∧
      MeasurePreserving E ((OrbitSurface.area H).comap Subtype.val)
        ((OrbitSurface.area G).comap Subtype.val) ∧
      LocalMobiusInverse H G E ∧ LocalMobiusInverse G H E.symm := by
  let B := OrbitSurface.projection H '' V
  let C := OrbitSurface.projection G '' V
  obtain ⟨E,hE⟩ := end_inclusion_homeomorph H G hHG V hOpen hLift
  have hB : IsOpen B := (OrbitSurface.isOpenQuotientMap_projection H).isOpenMap _ hOpen
  have hC : IsOpen C := (OrbitSurface.isOpenQuotientMap_projection G).isOpenMap _ hOpen
  let e := SubgroupLoops.inclusion H G hHG
  let μ := OrbitSurface.area H
  let ν := OrbitSurface.area G
  have hBVal := measurePreserving_subtype_coe (μa := μ) hB.measurableSet
  have hCVal := measurePreserving_subtype_coe (μa := ν) hC.measurableSet
  have hMP := end_inclusion_measurePreserving H G hHG V hOpen hV hLift
  refine ⟨E,hE,⟨E.continuous.measurable,?_⟩,?_,?_⟩
  · apply (MeasurableEmbedding.subtype_coe hC.measurableSet).map_injective
    calc
      _ = Measure.map ((Subtype.val : C → OrbitSurface G) ∘ E) (μ.comap Subtype.val) := by
        rw [Measure.map_map hCVal.measurable E.continuous.measurable]
      _ = Measure.map (e ∘ (Subtype.val : B → OrbitSurface H)) (μ.comap Subtype.val) :=
        congrArg (fun m : B → OrbitSurface G => Measure.map m (μ.comap Subtype.val)) (funext hE)
      _ = _ := (hMP.comp hBVal).map_eq.trans hCVal.map_eq.symm
  · intro z hz
    obtain ⟨x,hx,he⟩ := hz
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff G z x).mp he.symm
    change (g : SL(2,ℝ)) • z = x at hg
    have hW : IsOpen {w : ℍ | (g : SL(2,ℝ)) • w ∈ V} :=
      hOpen.preimage (continuous_const_smul (g : SL(2,ℝ)))
    have hz' : z ∈ {w : ℍ | (g : SL(2,ℝ)) • w ∈ V} := by
      change (g : SL(2,ℝ)) • z ∈ V
      rwa [hg]
    refine ⟨g,?_⟩
    filter_upwards [hW.mem_nhds hz'] with w hw
    refine ⟨⟨(g : SL(2,ℝ)) • w,hw,rfl⟩,?_⟩
    rw [hE,SubgroupLoops.inclusion_projection]
    exact OrbitSurface.projection_smul G g w
  · intro z hz
    have hW : IsOpen (OrbitSurface.projection H ⁻¹' B) :=
      hB.preimage (OrbitSurface.continuous_projection H)
    refine ⟨1,?_⟩
    filter_upwards [hW.mem_nhds hz] with w hw
    let x : B := ⟨OrbitSurface.projection H w,hw⟩
    have hRead : (E x).val = OrbitSurface.projection G ((1 : SL(2,ℝ)) • w) := by
      rw [hE,one_smul]
      exact SubgroupLoops.inclusion_projection H G hHG w
    refine ⟨hRead ▸ (E x).property,?_⟩
    have hEx : (⟨_,hRead ▸ (E x).property⟩ : C) = E x := Subtype.ext hRead.symm
    rw [hEx,E.symm_apply_apply]

end WP.V5.Spectral.SchulzeExact
