import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.LocalIsometryTransport
import Papers.WP.Proof.Geometry.HyperbolicMeasure
import Mathlib.Topology.Compactness.Lindelof

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace WP.V5.Stage1.IsometricTransplant

open Set Filter MeasureTheory WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open scoped UpperHalfPlane MatrixGroups _root_.Topology

/-- A local hyperbolic marking preserves the two actual restricted quotient
areas. The equality follows from the original injective chart area formula
and a disjoint refinement of a countable open cover. -/
theorem local_hyperbolic_measurePreserving (Γ Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    {U : Set (OrbitSurface Γ)} {V : Set (OrbitSurface Δ)}
    (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ₜ V) (he : LocalHyperbolicInverse Γ Δ e) :
    MeasurePreserving e ((OrbitSurface.area Γ).comap Subtype.val)
      ((OrbitSurface.area Δ).comap Subtype.val) := by
  classical
  let μ := (OrbitSurface.area Γ).comap (Subtype.val : U → OrbitSurface Γ)
  let ν := (OrbitSurface.area Δ).comap (Subtype.val : V → OrbitSurface Δ)
  let μ' := μ.map e
  have hmU := MeasurableEmbedding.subtype_coe hU.measurableSet
  have hmV := MeasurableEmbedding.subtype_coe hV.measurableSet
  have hlocal (y : V) : ∃ L : Set V, IsOpen L ∧ y ∈ L ∧
      ∀ s : Set V, s ⊆ L → MeasurableSet s → μ' s = ν s := by
    obtain ⟨z,hz⟩ := OrbitSurface.projection_surjective Δ y.val
    have hzV : OrbitSurface.projection Δ z ∈ V := hz ▸ y.property
    obtain ⟨E,hP⟩ := he z hzV
    obtain ⟨S,hsubset,hS,hzS⟩ := mem_nhds_iff.mp hP
    let cΓ := (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph
    let cΔ := (OrbitSurface.projection_isCoveringMap Δ).isLocalHomeomorph
    let τΓ := cΓ.localInverseAt (E z)
    let τΔ := cΔ.localInverseAt z
    let p (x : ℍ) := E x
    have hp : Continuous p := E.continuous
    let W := S ∩ τΔ.target ∩ p ⁻¹' τΓ.target
    have hWo : IsOpen W := (hS.inter τΔ.open_target).inter (τΓ.open_target.preimage hp)
    have hzW : z ∈ W := ⟨⟨hzS,cΔ.self_mem_localInverseAt_target⟩,cΓ.self_mem_localInverseAt_target⟩
    have hMark (w : ℍ) (hw : w ∈ W) : ∃ hu : OrbitSurface.projection Γ (p w) ∈ U,
        (e ⟨OrbitSurface.projection Γ (p w),hu⟩).val = OrbitSurface.projection Δ w :=
      hsubset hw.1.1
    have hInjΓ : InjOn (OrbitSurface.projection Γ) (p '' W) := by
      rw [←cΓ.localInverseAt_symm (E z)]
      exact τΓ.symm.injOn.mono (by rintro _ ⟨w,hw,rfl⟩; exact hw.2)
    have hInjΔ : InjOn (OrbitSurface.projection Δ) W := by
      rw [←cΔ.localInverseAt_symm z]
      exact τΔ.symm.injOn.mono (fun _ hw => hw.1.2)
    let L := (Subtype.val : V → OrbitSurface Δ) ⁻¹' (OrbitSurface.projection Δ '' W)
    have hLo : IsOpen L := ((OrbitSurface.isOpenQuotientMap_projection Δ).isOpenMap _ hWo).preimage
      continuous_subtype_val
    have hyL : y ∈ L := ⟨z,hzW,hz⟩
    refine ⟨L,hLo,hyL,?_⟩
    intro s hsL hs
    let B := W ∩ OrbitSurface.projection Δ ⁻¹' ((Subtype.val : V → OrbitSurface Δ) '' s)
    have hB : MeasurableSet B := hWo.measurableSet.inter
      ((hmV.measurableSet_image.mpr hs).preimage (OrbitSurface.measurable_projection Δ))
    have hB_W : B ⊆ W := inter_subset_left
    have hB_im : OrbitSurface.projection Δ '' B = (Subtype.val : V → OrbitSurface Δ) '' s := by
      apply Subset.antisymm
      · rintro _ ⟨w,hw,rfl⟩
        exact hw.2
      · rintro _ ⟨v,hv,rfl⟩
        obtain ⟨w,hw,hwv⟩ := hsL hv
        exact ⟨w,⟨hw,⟨v,hv,hwv.symm⟩⟩,hwv⟩
    have hBp_im : OrbitSurface.projection Γ '' (p '' B) =
        (Subtype.val : U → OrbitSurface Γ) '' (e ⁻¹' s) := by
      apply Subset.antisymm
      · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
        obtain ⟨v,hv,hve⟩ := hw.2
        obtain ⟨hu,heq⟩ := hMark w (hB_W hw)
        have huv : e ⟨OrbitSurface.projection Γ (p w),hu⟩ = v := Subtype.ext (heq.trans hve.symm)
        exact ⟨⟨OrbitSurface.projection Γ (p w),hu⟩,show e ⟨_,hu⟩ ∈ s from huv ▸ hv,rfl⟩
      · rintro _ ⟨u,hu,rfl⟩
        obtain ⟨w,hw,hwv⟩ := hsL hu
        have hwB : w ∈ B := ⟨hw,⟨e u,hu,hwv.symm⟩⟩
        obtain ⟨hu',heq⟩ := hMark w hw
        have hwu : (⟨OrbitSurface.projection Γ (p w),hu'⟩ : U) = u :=
          e.injective (Subtype.ext (heq.trans hwv))
        exact ⟨p w,⟨w,hwB,rfl⟩,congrArg Subtype.val hwu⟩
    let ep : ℍ ≃ₜ ℍ := E.toHomeomorph
    have hBp : MeasurableSet (p '' B) := ep.measurableEmbedding.measurableSet_image.mpr hB
    have hmp : MeasurePreserving p (volume : Measure ℍ) volume :=
      hyperbolic_isometry_measurePreserving E E.isometry
    have heqB : volume (p '' B) = volume B := by
      have heq := hmp.measure_preimage hBp.nullMeasurableSet
      have he' : p ⁻¹' (p '' B) = B := ep.injective.preimage_image B
      rw [he'] at heq
      exact heq.symm
    change (μ.map e) s = ν s
    rw [Measure.map_apply e.continuous.measurable hs]
    rw [Measure.comap_apply Subtype.val Subtype.val_injective (fun _ ht => hmU.measurableSet_image.mpr ht)
      (OrbitSurface.area Γ) (hs.preimage e.continuous.measurable),
      Measure.comap_apply Subtype.val Subtype.val_injective (fun _ ht => hmV.measurableSet_image.mpr ht)
      (OrbitSurface.area Δ) hs, ← hBp_im, ← hB_im,
      OrbitSurface.area_image Γ hBp (hInjΓ.mono (image_mono hB_W)),
      OrbitSurface.area_image Δ hB (hInjΔ.mono hB_W)]
    exact heqB
  refine ⟨e.continuous.measurable,?_⟩
  change μ' = ν
  by_cases hne : Nonempty V
  · let : Nonempty V := hne
    choose L hLo hyL hEq using hlocal
    obtain ⟨c,hc⟩ := isLindelof_univ.indexed_countable_subcover L hLo
      (fun y _ => mem_iUnion.mpr ⟨y,hyL y⟩)
    ext s hs
    let D (n : ℕ) := s ∩ disjointed (fun j => L (c j)) n
    have hD (n : ℕ) : MeasurableSet (D n) :=
      hs.inter (MeasurableSet.disjointed (fun j => (hLo (c j)).measurableSet) n)
    have hDis : Pairwise (fun i j => Disjoint (D i) (D j)) :=
      pairwise_disjoint_mono (disjoint_disjointed _) (fun _ => inter_subset_right)
    have hCover : (⋃ n, D n) = s := by
      simp only [D,←inter_iUnion,iUnion_disjointed,univ_subset_iff.mp hc,inter_univ]
    rw [← hCover, measure_iUnion hDis hD, measure_iUnion hDis hD]
    exact tsum_congr (fun n => hEq (c n) (D n) (inter_subset_right.trans (disjointed_subset _ _)) (hD n))
  · let : IsEmpty V := ⟨fun y => hne ⟨y⟩⟩
    exact Subsingleton.elim _ _

theorem local_mobius_measurePreserving (Γ Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    {U : Set (OrbitSurface Γ)} {V : Set (OrbitSurface Δ)}
    (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ₜ V) (he : LocalMobiusInverse Γ Δ e) :
    MeasurePreserving e ((OrbitSurface.area Γ).comap Subtype.val)
      ((OrbitSurface.area Δ).comap Subtype.val) :=
  local_hyperbolic_measurePreserving Γ Δ hU hV e (he.toHyperbolic Γ Δ)

end WP.V5.Stage1.IsometricTransplant
