import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.CoreInterior
import Papers.WP.Proof.Geometry.ActualCoreInterior.Convex
import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.OrbitMonodromy

/-! A compact connected full-monodromy carrier in the actual quotient core. -/

noncomputable section

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FGCore

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreCover WP.V5.Stage1.CyclicFaces
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

/-- Replacing a finite set of deck generators by true paths retains the
complete ambient monodromy in one compact connected subregion. -/
theorem compact_connected_fullDeck_carrier
    (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ] [Group.FG D]
    (U : Set (OrbitSurface D)) (z : ℍ) (hz : OrbitSurface.projection D z ∈ U)
    (hFull : subregionDeckGroup D U z hz = ⊤) :
    ∃ (K : Set (OrbitSurface D)) (hzK : OrbitSurface.projection D z ∈ K),
      IsCompact K ∧ IsConnected K ∧ K ⊆ U ∧ subregionDeckGroup D K z hzK = ⊤ := by
  classical
  obtain ⟨S,hS⟩ := Group.fg_def.mp (show Group.FG D from inferInstance)
  let T := insert 1 S
  let oneT : ↥T := ⟨1,Finset.mem_insert_self _ _⟩
  have hPath (a : ↥T) : JoinedIn (OrbitSurface.projection D ⁻¹' U) z (a.val • z) := by
    apply (mem_subregionDeckGroup_iff_joinedIn D U z hz a.val).mp
    rw [hFull]
    exact Subgroup.mem_top _
  let F (a : ↥T) := (hPath a).somePath
  let p (a : ↥T) := OrbitSurface.projection D ∘ F a
  let K := ⋃ a : ↥T, range (p a)
  have hContinuous (a : ↥T) : Continuous (p a) :=
    (OrbitSurface.continuous_projection D).comp (F a).continuous
  have hzRange (a : ↥T) : OrbitSurface.projection D z ∈ range (p a) := by
    exact ⟨0,congrArg (OrbitSurface.projection D) (F a).source⟩
  have hzK : OrbitSurface.projection D z ∈ K := mem_iUnion.mpr ⟨oneT,hzRange oneT⟩
  refine ⟨K,hzK,isCompact_iUnion (fun a => isCompact_range (hContinuous a)),?_,?_,?_⟩
  · exact ⟨⟨_,hzK⟩,isPreconnected_iUnion ⟨_,mem_iInter.mpr hzRange⟩
      (fun a => isPreconnected_range (hContinuous a))⟩
  · rintro y hy
    obtain ⟨a,t,rfl⟩ := mem_iUnion.mp hy
    exact (hPath a).somePath_mem t
  · apply le_antisymm le_top
    rw [← hS,Subgroup.closure_le]
    intro a ha
    let aa : ↥T := ⟨a,Finset.mem_insert_of_mem ha⟩
    exact (mem_subregionDeckGroup_iff_joinedIn D K z hzK a).mpr
      ⟨F aa,fun t => mem_iUnion.mpr ⟨aa,mem_range_self t⟩⟩

/-- Finite generation gives a compact carrier wholly inside the interior
of the original projected convex core and with full based monodromy. -/
theorem original_core_interior_compact_fullDeck_carrier
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (l : SL2Lift Γ) (hfg : Γ.FG) (hnc : ¬IsCyclic Γ) :
    letI := CoherentLift.lift_discrete Γ l
    letI := CoherentLift.lift_free Γ l
    ∃ (z : ℍ) (K : Set (OrbitSurface l.group)) (hzK : OrbitSurface.projection l.group z ∈ K),
      IsCompact K ∧ IsConnected K ∧
      K ⊆ interior (imageDomain l.group (coreDomain Γ)) ∧
      subregionDeckGroup l.group K z hzK = ⊤ := by
  let := CoherentLift.lift_discrete Γ l
  let := CoherentLift.lift_free Γ l
  let : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr hfg
  let : Group.FG l.group :=
    Group.fg_of_surjective (f := l.equivalence.symm.toMonoidHom) l.equivalence.symm.surjective
  let : LocallyPathConnectedSpace ℍ :=
    Axial.CyclicCoordinates.planeCoordinates.symm.locallyPathConnectedSpace
  let U := interior (imageDomain l.group (coreDomain Γ))
  have hInv : Invariant l.group (coreDomain Γ) := core_invariant Γ l
  have hpre : OrbitSurface.projection l.group ⁻¹' U = interior (coreDomain Γ) :=
    preimage_interior l.group (coreDomain Γ) hInv
  obtain ⟨z,hz⟩ := coreDomain_interior_nonempty_of_noncyclic Γ l hnc
  have hzU : OrbitSurface.projection l.group z ∈ U := by
    change z ∈ OrbitSurface.projection l.group ⁻¹' U
    rwa [hpre]
  have hp : IsPathConnected (interior (coreDomain Γ)) :=
    isOpen_interior.isConnected_iff_isPathConnected.mp
      ⟨⟨z,hz⟩,WP.V5.Stage1.CoreInterior.geodesic_convex_interior_preconnected
        _ (coreDomain_convex Γ)⟩
  have hFull : subregionDeckGroup l.group U z hzU = ⊤ := by
    apply le_antisymm le_top
    intro g _
    apply (mem_subregionDeckGroup_iff_joinedIn l.group U z hzU g).mpr
    rw [hpre]
    have hg : g • z ∈ interior (coreDomain Γ) := by
      rw [← hpre]
      change OrbitSurface.projection l.group (g • z) ∈ U
      rwa [OrbitSurface.projection_smul]
    exact hp.joinedIn z hz (g • z) hg
  obtain ⟨K,hzK,hK⟩ := compact_connected_fullDeck_carrier l.group U z hzU hFull
  exact ⟨z,K,hzK,hK⟩

end WP.V5.Stage1.FGCore
