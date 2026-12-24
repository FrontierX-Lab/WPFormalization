import Papers.WP.Proof.Geometry.ParabolicPreciseInvariance
import Papers.WP.Proof.Geometry.HyperbolicSubgroupLoops

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Metric Topology

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel

/-- The image of the genuine displacement horoball in its actual cyclic
quotient. This retains the existing orbit quotient topology. -/
def cyclicCusp (A : SL(2, ℝ)) (e : ℝ) : Set (OrbitSurface (Subgroup.zpowers A)) :=
  OrbitSurface.projection (Subgroup.zpowers A) '' displacementRegion A e

theorem isOpen_cyclicCusp (A : SL(2, ℝ)) (e : ℝ) : IsOpen (cyclicCusp A e) :=
  (OrbitSurface.isOpenQuotientMap_projection _).isOpenMap _
    (isOpen_displacementRegion A e)

theorem projection_mem_cyclicCusp (A : SL(2, ℝ)) (e : ℝ) (z : ℍ) :
    OrbitSurface.projection (Subgroup.zpowers A) z ∈ cyclicCusp A e ↔
      z ∈ displacementRegion A e := by
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff _ w z).mp he
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp a.property
    change (a : SL(2, ℝ)) • w = z at ha
    rw [← hn] at ha
    rw [← ha]
    exact (zpow_mem_displacementRegion A e n w).mpr hw
  · intro hz
    exact ⟨z,hz,rfl⟩

/-- The canonical map from the actual parabolic cyclic cover into the same
original ambient orbit surface. -/
def cuspInclusion (Γ : Subgroup SL(2, ℝ)) (γ : Γ) :
    C(OrbitSurface (Subgroup.zpowers (γ : SL(2, ℝ))), OrbitSurface Γ) :=
  SubgroupLoops.inclusion _ Γ (Subgroup.zpowers_le.mpr γ.property)

@[simp] theorem cuspInclusion_projection (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (z : ℍ) :
    cuspInclusion Γ γ (OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) z) =
      OrbitSurface.projection Γ z := rfl

theorem cuspInclusion_isOpenMap (Γ : Subgroup SL(2, ℝ)) (γ : Γ) :
    IsOpenMap (cuspInclusion Γ γ) := by
  apply IsOpenMap.of_comp (OrbitSurface.continuous_projection _)
    (OrbitSurface.projection_surjective _)
  exact (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap

/-- The actual cyclic cusp injects into the original surface. Its precise
invariance was proved from the discrete free action and Margulis theorem. -/
theorem cuspInclusion_injOn (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2)
    (hprim : ∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ γ)
    (e : ℝ) (he : e ≤ 1/4) : Set.InjOn (cuspInclusion Γ γ) (cyclicCusp γ e) := by
  rintro p ⟨z,hz,rfl⟩ q ⟨w,hw,rfl⟩ hpq
  change OrbitSurface.projection Γ z = OrbitSurface.projection Γ w at hpq
  obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp hpq
  have haw : (a : SL(2, ℝ)) • z ∈ displacementRegion γ e := by
    change a • z ∈ displacementRegion γ e
    rwa [ha]
  obtain ⟨n,hn⟩ := parabolic_identification_is_power Γ γ hγne ht hprim e he a z hz haw
  apply (OrbitSurface.projection_eq_iff _ z w).mpr
  refine ⟨⟨(γ : SL(2, ℝ)) ^ n, Subgroup.zpow_mem_zpowers _ n⟩, ?_⟩
  change (γ : SL(2, ℝ)) ^ n • z = w
  change (a : SL(2, ℝ)) • z = w at ha
  simpa only [hn, Subgroup.coe_zpow] using ha

/-- The actual parabolic cusp is open embedded in the same original
OrbitSurface. No compactness, finite-area, or cusp-embedding input is used. -/
theorem cuspInclusion_isOpenEmbedding (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2)
    (hprim : ∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ γ)
    (e : ℝ) (he : e ≤ 1/4) :
    IsOpenEmbedding (fun p : cyclicCusp γ e => cuspInclusion Γ γ p.val) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (cuspInclusion Γ γ).continuous.comp continuous_subtype_val
  · intro p q hpq
    exact Subtype.ext (cuspInclusion_injOn Γ γ hγne ht hprim e he p.property q.property hpq)
  · exact (cuspInclusion_isOpenMap Γ γ).comp (isOpen_cyclicCusp γ e).isOpenMap_subtype_val

theorem cuspInclusion_image (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (e : ℝ) :
    cuspInclusion Γ γ '' cyclicCusp γ e =
      OrbitSurface.projection Γ '' displacementRegion γ e := by
  rw [cyclicCusp, Set.image_image]
  rfl

end WP.Geometry.HyperbolicCusps
