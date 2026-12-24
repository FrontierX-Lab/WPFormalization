import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalDomainArea
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalDomainFiniteGeneration
import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Actual

/-! Realization of the original domain's hull using exactly its lifted
monodromy subgroup and the ambient coherent lift. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1 WP.V5.Stage1.CyclicMetric

variable (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
  (Ω : Set (OrbitSurface l.group)) (x : ℍ)

local instance : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
local instance : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l
local notation "H" => componentGroup l.group Ω x

private def originalDomainPSLHom : H →* PSL2 :=
  Γ.subtype.comp (l.equivalence.toMonoidHom.comp
    (Subgroup.inclusion (componentGroup_le l.group Ω x)))

/-- The actual downstairs domain subgroup in PSL₂, obtained from the
stabilizer of its source lift and the same ambient coherent map. -/
def originalDomainPSLGroup : Subgroup PSL2 :=
  (originalDomainPSLHom Γ l Ω x).range

local notation "G" => originalDomainPSLGroup Γ l Ω x

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem originalDomainPSLGroup_le : G ≤ Γ := by
  rintro g ⟨a, rfl⟩
  exact (l.equivalence (Subgroup.inclusion (componentGroup_le l.group Ω x) a)).property

/-- Finite generation for the actual anchored-domain PSL subgroup follows
from compactness and the physical one-sided boundary slices. -/
theorem originalDomainPSLGroup_fg [PathConnectedSpace Ω]
    (hΩ : IsOpen Ω) (hx : OrbitSurface.projection l.group x ∈ Ω)
    (hCompact : IsCompact (closure Ω))
    (hNear : ∀ q ∈ frontier Ω, ∀ V₀ ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V)) :
    Subgroup.FG G := by
  have hTop := actual_original_domain_stabilizer_top_fg l.group Ω x hΩ hx hCompact hNear
  have hMap := subgroup_map_finite_generation (originalDomainPSLHom Γ l Ω x) ⊤ hTop
  rw [Subgroup.map_top] at hMap
  exact hMap

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- An actual loop entirely inside the original domain supplies the
corresponding original projective deck element to its monodromy subgroup. -/
theorem originalDomainPSLGroup_mem_of_based_path
    (a : Γ) (f : Path x ((l.equivalence.symm a) • x))
    (hf : ∀ t : unitInterval, OrbitSurface.projection l.group (f t) ∈ Ω) :
    (a : PSL2) ∈ G := by
  let b := l.equivalence.symm a
  let C := connectedComponentIn (OrbitSurface.projection l.group ⁻¹' Ω) x
  have hx : x ∈ C := mem_connectedComponentIn (f.source ▸ hf 0)
  have hEnd : b • x ∈ C := by
    apply (isConnected_range f.continuous).isPreconnected.subset_connectedComponentIn
      (show x ∈ range f from ⟨0,f.source⟩)
      (range_subset_iff.mpr hf)
    exact ⟨1,f.target⟩
  have hH : (b : SL(2,ℝ)) ∈ H := Subgroup.mem_map.mpr
    ⟨b,mem_component_stabilizer_of_point l.group Ω x b x hx hEnd,rfl⟩
  refine ⟨⟨b,hH⟩,?_⟩
  change (l.equivalence b : PSL2) = (a : PSL2)
  rw [MulEquiv.apply_symm_apply]

local instance : DiscreteTopology G := DiscreteTopology.of_subset
  (inferInstance : DiscreteTopology Γ) (originalDomainPSLGroup_le Γ l Ω x)

local instance : IsCancelSMul G ℍ := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro a z ha
  let e := Subgroup.inclusion (originalDomainPSLGroup_le Γ l Ω x)
  apply (Subgroup.inclusion_injective (originalDomainPSLGroup_le Γ l Ω x))
  rw [map_one]
  exact IsCancelSMul.eq_one_of_smul (g := e a) (x := z) ha

/-- No new choice of an SL₂ lift is required for the hull subgroup. Its
matrix group is definitionally the stabilizer used in the area comparison. -/
def originalDomainCoherentLift : SL2Lift G where
  group := H
  equivalence := MonoidHom.ofInjective (f := originalDomainPSLHom Γ l Ω x)
    (Subtype.val_injective.comp (l.equivalence.injective.comp (Subgroup.inclusion_injective _)))
  projects a := l.projects (Subgroup.inclusion (componentGroup_le l.group Ω x) a)

local notation "C" => CoreCover.coreDomain G

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The two successive quotient projections give the same physical set
as direct projection of the actual axes hull. -/
theorem original_projected_axes_hull_eq :
    SubgroupLoops.inclusion H l.group (componentGroup_le l.group Ω x) '' imageDomain H C =
      OrbitSurface.projection l.group '' C := by
  rw [ConvexDomain.imageDomain,image_image]
  rfl

/-- The original deterministic exterior-area clause of (X.5), with the
literal projected axes hull of the original domain's monodromy. The domain
regularity is stated as one-sided connected slices and locally finite H¹
of the old boundary. Neither added cusp area nor new waist length is used. -/
theorem actual_original_axes_hull_exterior_area_le_frontier [PathConnectedSpace Ω]
    (hΩ : IsOpen Ω) (hx : OrbitSurface.projection l.group x ∈ Ω)
    (hNear : ∀ q ∈ frontier Ω, ∀ V₀ ∈ 𝓝 q, ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V))
    (hFinite : OrbitSurface.area l.group Ω ≠ ⊤)
    (hLocal : ∀ K : Set ℍ, IsCompact K → (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier (OrbitSurface.projection l.group ⁻¹' Ω) ∩ K) < ⊤)
    (hFG : Subgroup.FG G) (hNonElem : ¬IsCyclic G) :
    OrbitSurface.area l.group
      (Ω \ (SubgroupLoops.inclusion H l.group (componentGroup_le l.group Ω x) '' imageDomain H C)) ≤
      (Measure.hausdorffMeasure 1 : Measure (OrbitSurface l.group)) (frontier Ω) := by
  let h := originalDomainCoherentLift Γ l Ω x
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le _ l.group (componentGroup_le l.group Ω x)
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le _ l.group (componentGroup_le l.group Ω x)
  obtain ⟨⟨o, ho⟩, hGeo, _, _⟩ :=
    StrongFGCore.Classical.finitelyGenerated_core_geometry G h hFG hNonElem
  exact actual_original_domain_exterior_area_le_original_frontier l.group Ω x hΩ hx hNear hFinite hLocal
    C (FGCore.core_invariant G h) (CoreCover.coreDomain_closed G)
    (CoreCover.coreDomain_convex G) hGeo
    (WP.V5.Stage1.CompactCoreBoundary.core_boundary_compact G h hFG hNonElem) o ho

end WP.V5.Local.ConformalWitness.AnchoredHull
