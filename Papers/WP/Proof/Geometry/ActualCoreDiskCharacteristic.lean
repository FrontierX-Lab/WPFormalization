import Papers.WP.Proof.Geometry.ActualCoreBoundaryImage
import Papers.WP.Proof.Geometry.ActualTruncatedJordanFill
import Papers.WP.Proof.Geometry.JordanClosedSquareModel

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric _root_.Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Topology.PlanarJordanBridge

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (o : ℍ) (δ : ℝ)

/-- Only the original Klein coordinates followed by the existing real-plane coordinates. -/
def actualCorePlaneChart : ℍ → Schoenflies.Plane := complexPlaneHomeomorph ∘ klein

theorem isOpenEmbedding_actualCorePlaneChart : IsOpenEmbedding (actualCorePlaneChart) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (complexPlaneHomeomorph.continuous.comp continuous_klein)
    (complexPlaneHomeomorph.injective.comp klein_injective)
    (complexPlaneHomeomorph.isOpenMap.comp isOpenMap_klein_actual)

/-- A restriction of genuine coordinates, with no shape assumption on the lift. -/
def actualTruncatedPlaneHomeomorph : actualTruncatedCell Γ o δ ≃ₜ
    (actualCorePlaneChart '' actualTruncatedCell Γ o δ) :=
  (isOpenEmbedding_actualCorePlaneChart).toIsEmbedding.homeomorphImage _

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
@[simp] theorem actualTruncatedPlaneHomeomorph_apply (z : actualTruncatedCell Γ o δ) :
    (actualTruncatedPlaneHomeomorph Γ o δ z : Schoenflies.Plane) =
      actualCorePlaneChart z := rfl

theorem actualCorePlaneChart_frontier (hf : OrbitSurface.area Γ univ ≠ ⊤) (hδ : 0 < δ) :
    actualCorePlaneChart '' frontier (actualTruncatedCell Γ o δ) =
      frontier (actualCorePlaneChart '' actualTruncatedCell Γ o δ) := by
  rw [actualCorePlaneChart, image_comp, image_comp, ← Homeomorph.image_frontier,
    klein_frontier_actualTruncatedCell Γ o δ hδ hf]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem actualCorePlaneChart_interior :
    (actualCorePlaneChart) ⁻¹'
      interior (actualCorePlaneChart '' actualTruncatedCell Γ o δ) =
        interior (actualTruncatedCell Γ o δ) := by
  rw [isOpenEmbedding_actualCorePlaneChart.isOpenMap.preimage_interior_eq_interior_preimage
      isOpenEmbedding_actualCorePlaneChart.continuous,
    (isOpenEmbedding_actualCorePlaneChart).injective.preimage_image]

/-- Actual Jordan geometry supplies every characteristic-map condition. The final
normal-data producer below will construct both geometric hypotheses at the same depth. -/
theorem exists_actualCoreCharacteristic_of_jordan
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (hδ : 0 < δ)
    (ho : o ∈ interior (actualTruncatedCell Γ o δ))
    (hJ : Schoenflies.IsJordanCurve
      (frontier (actualCorePlaneChart '' actualTruncatedCell Γ o δ)))
    (hfill : actualCorePlaneChart '' actualTruncatedCell Γ o δ =
      frontier (actualCorePlaneChart '' actualTruncatedCell Γ o δ) ∪
        Schoenflies.inside
          (frontier (actualCorePlaneChart '' actualTruncatedCell Γ o δ))) :
    ∃ χ : (Fin 2 → ℝ) → deepParabolicTruncation Γ δ,
      ContinuousOn χ (closedBall 0 1) ∧
      BijOn χ (ball 0 1) (actualCoreBoundaryImage Γ o δ)ᶜ ∧
      MapsTo χ (sphere 0 1) (actualCoreBoundaryImage Γ o δ) ∧
      χ '' closedBall 0 1 = univ := by
  classical
  let L := actualTruncatedCell Γ o δ
  let j := actualCorePlaneChart
  let S := j '' L
  let C := frontier S
  obtain ⟨f, g, hfc, _hgc, hfS, _hgB, hgf, hfi, hfb⟩ :=
    WP.Topology.ClosedSquareModel.exists_jordan_closed_square_parameterization C hJ
  have hfillS : S = C ∪ Schoenflies.inside C := hfill
  have hinside : Schoenflies.inside C = interior S := by
    rw [← self_sdiff_frontier S]
    change Schoenflies.inside C = S \ C
    rw [hfillS]
    ext z
    constructor
    · intro hz
      exact ⟨Or.inr hz, Schoenflies.inside_subset_compl hz⟩
    · rintro ⟨hz, hn⟩
      exact hz.resolve_left hn
  have hfL (x : closedBall (0 : Fin 2 → ℝ) 1) : f x ∈ S := by
    rw [hfillS]
    exact hfS x.property
  let e := actualTruncatedPlaneHomeomorph Γ o δ
  let p : closedBall (0 : Fin 2 → ℝ) 1 → L := fun x => e.symm ⟨f x, hfL x⟩
  have hpc : Continuous p := e.symm.continuous.comp
    ((continuousOn_iff_continuous_domRestrict.mp hfc).subtype_mk hfL)
  have hpj (x : closedBall (0 : Fin 2 → ℝ) 1) : j (p x) = f x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨f x, hfL x⟩)
  have hpi (x : Fin 2 → ℝ) (hx : x ∈ ball 0 1) :
      (p ⟨x, ball_subset_closedBall hx⟩ : ℍ) ∈ interior L := by
    rw [← actualCorePlaneChart_interior Γ o δ]
    change j (p ⟨x, ball_subset_closedBall hx⟩) ∈ interior S
    rw [hpj, ← hinside, ← hfi]
    exact ⟨x, hx, rfl⟩
  let q := actualDirichletLiftProjection Γ o (deepParabolicTruncation Γ δ)
  let χ : (Fin 2 → ℝ) → deepParabolicTruncation Γ δ := fun x =>
    if hx : x ∈ closedBall 0 1 then q (p ⟨x, hx⟩) else q ⟨o, interior_subset ho⟩
  have hχ (x : Fin 2 → ℝ) (hx : x ∈ closedBall 0 1) : χ x = q (p ⟨x, hx⟩) :=
    dite_eq_left hx
  have hqc : Continuous q :=
    ((OrbitSurface.continuous_projection Γ).comp continuous_subtype_val).subtype_mk _
  refine ⟨χ, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact (hqc.comp hpc).congr (fun x => (hχ x x.property).symm)
  · intro x hx
    rw [← actualCoreInterior_range_eq_compl Γ o δ, hχ x (ball_subset_closedBall hx)]
    exact ⟨⟨p ⟨x, ball_subset_closedBall hx⟩, hpi x hx⟩, rfl⟩
  · intro x hx y hy hxy
    have hpxy : p ⟨x, ball_subset_closedBall hx⟩ = p ⟨y, ball_subset_closedBall hy⟩ := by
      apply Subtype.ext
      apply interior_dirichlet_projection_fiber Γ o _ _
        (interior_mono (show L ⊆ dirichletCell Γ o from inter_subset_left) (hpi x hx))
        (p ⟨y, ball_subset_closedBall hy⟩).property.1
      exact congrArg Subtype.val
        ((hχ x (ball_subset_closedBall hx)).symm.trans
          (hxy.trans (hχ y (ball_subset_closedBall hy))))
    have hfxy : f x = f y := (hpj _).symm.trans
      ((congrArg j (congrArg Subtype.val hpxy)).trans (hpj _))
    exact hgf.1.injOn (ball_subset_closedBall hx) (ball_subset_closedBall hy) hfxy
  · intro y hy
    obtain ⟨z, hz⟩ := (actualCoreInterior_range_eq_compl Γ o δ ▸ hy)
    have hjz : j z ∈ Schoenflies.inside C := by
      rw [hinside]
      change (z : ℍ) ∈ j ⁻¹' interior S
      rw [actualCorePlaneChart_interior Γ o δ]
      exact z.property
    obtain ⟨x, hx, hfx⟩ := (hfi ▸ hjz)
    refine ⟨x, hx, ?_⟩
    rw [hχ x (ball_subset_closedBall hx)]
    have hpz : (p ⟨x, ball_subset_closedBall hx⟩ : ℍ) = z :=
      (isOpenEmbedding_actualCorePlaneChart).injective ((hpj _).trans hfx)
    apply Subtype.ext
    exact (congrArg (OrbitSurface.projection Γ) hpz).trans (congrArg Subtype.val hz)
  · intro x hx
    have hxc : x ∈ closedBall 0 1 := sphere_subset_closedBall hx
    rw [hχ x hxc]
    refine ⟨p ⟨x, hxc⟩, ?_, rfl⟩
    have hfj : j (p ⟨x, hxc⟩) ∈ C := by
      rw [hpj, ← hfb]
      exact ⟨x, hx, rfl⟩
    change actualCorePlaneChart (p ⟨x, hxc⟩) ∈
      frontier (actualCorePlaneChart '' actualTruncatedCell Γ o δ) at hfj
    rw [← actualCorePlaneChart_frontier Γ o δ hf hδ] at hfj
    obtain ⟨z, hz, he⟩ := hfj
    exact ((isOpenEmbedding_actualCorePlaneChart).injective he) ▸ hz
  · apply eq_univ_of_forall
    intro y
    obtain ⟨z, hz⟩ := surjective_actualDirichletLiftProjection Γ o
      (deepParabolicTruncation Γ δ) y
    have hjz : j z ∈ C ∪ Schoenflies.inside C := by
      rw [← hfillS]
      exact ⟨z, z.property, rfl⟩
    let x := g (j z)
    have hx : x ∈ closedBall 0 1 := _hgB hjz
    refine ⟨x, hx, ?_⟩
    rw [hχ x hx]
    have hpz : (p ⟨x, hx⟩ : ℍ) = z :=
      (isOpenEmbedding_actualCorePlaneChart).injective
        ((hpj _).trans (hgf.2 hjz))
    apply Subtype.ext
    exact (congrArg (OrbitSurface.projection Γ) hpz).trans (congrArg Subtype.val hz)

end WP.Geometry.HyperbolicDirichlet
