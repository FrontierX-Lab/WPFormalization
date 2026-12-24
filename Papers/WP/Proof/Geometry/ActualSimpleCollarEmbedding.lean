import Papers.WP.Proof.Geometry.ActualSimpleCollarArea

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Metric Topology
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel Axial Classification CyclicCoordinates

/-- The existing subgroup-to-surface map for the actual cyclic subgroup. -/
def cyclicInclusion (Γ : Subgroup SL(2, ℝ)) (γ : Γ) :
    C(OrbitSurface (Subgroup.zpowers (γ : SL(2, ℝ))), OrbitSurface Γ) :=
  SubgroupLoops.inclusion _ Γ (Subgroup.zpowers_le.mpr γ.property)

@[simp] theorem cyclicInclusion_projection (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (z : ℍ) :
    cyclicInclusion Γ γ (OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) z) =
      OrbitSurface.projection Γ z := rfl

theorem cyclicInclusion_isOpenMap (Γ : Subgroup SL(2, ℝ)) (γ : Γ) :
    IsOpenMap (cyclicInclusion Γ γ) := by
  apply IsOpenMap.of_comp (OrbitSurface.continuous_projection _)
    (OrbitSurface.projection_surjective _)
  exact (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap

theorem image_cyclicTube (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (w : ℝ) :
    let := cyclic_discreteTopology γ hγ
    let := cyclic_isCancelSMul γ hγ
    cyclicInclusion Γ γ '' cyclicTube γ hγ w =
      {p | infDist p (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)) < w} := by
  let := cyclic_discreteTopology γ hγ
  let := cyclic_isCancelSMul γ hγ
  dsimp only
  rw [← projection_image_tubePeriodStrip, Set.image_image]
  exact projection_image_axisPeriodStrip Γ γ hγ w

theorem simple_lift_cyclicInclusion_injOn (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hend : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) :
    let := cyclic_discreteTopology γ hγ
    let := cyclic_isCancelSMul γ hγ
    Set.InjOn (cyclicInclusion Γ γ)
      (cyclicTube γ hγ (Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))) := by
  let := cyclic_discreteTopology γ hγ
  let := cyclic_isCancelSMul γ hγ
  dsimp only
  intro p hp q hq he
  rw [← projection_image_tubePeriodStrip] at hp hq
  obtain ⟨z, hz, rfl⟩ := hp
  obtain ⟨u, hu, rfl⟩ := hq
  change OrbitSurface.projection Γ z = OrbitSurface.projection Γ u at he
  have hzu := simple_lift_projection_injOn_standard_strip Γ f hf F hF γ hend hγ hz hu he
  rw [hzu]

/-- The actual cyclic standard collar is an open embedded subset of the
same actual ambient quotient surface. Its image is the actual metric tube
computed in `image_cyclicTube`; this is more than an injective coordinate map. -/
theorem simple_lift_cyclic_collar_isOpenEmbedding (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hend : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) :
    let := cyclic_discreteTopology γ hγ
    let := cyclic_isCancelSMul γ hγ
    IsOpenEmbedding (fun p : cyclicTube γ hγ
      (Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))) =>
        cyclicInclusion Γ γ p.val) := by
  let := cyclic_discreteTopology γ hγ
  let := cyclic_isCancelSMul γ hγ
  dsimp only
  have hi := simple_lift_cyclicInclusion_injOn Γ f hf F hF γ hend hγ
  dsimp only at hi
  have ho : IsOpen (cyclicTube γ hγ
      (Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))) :=
    isOpen_lt (continuous_infDist_pt _) continuous_const
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (cyclicInclusion Γ γ).continuous.comp continuous_subtype_val
  · intro p q hpq
    exact Subtype.ext (hi p.property q.property hpq)
  · exact (cyclicInclusion_isOpenMap Γ γ).comp ho.isOpenMap_subtype_val

end WP.Geometry.HyperbolicCollar
