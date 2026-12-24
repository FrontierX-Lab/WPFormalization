import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.ActualExteriorCuffLifts

/-! Compactness of the original cutoff from circles in the regular carrier boundary. -/

noncomputable section

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FGCore

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreCover
open WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCompactCore

/-- A simple boundary cuff through each physical boundary point identifies
one compact or cyclic exterior lift for every actual complementary component.
The previously established exterior estimate then gives the original cutoff. -/
theorem original_core_compact_truncation_of_regular_boundary_cuffs
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (l : SL2Lift Γ) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hnc : ¬ IsCyclic Γ) (K : Set (OrbitSurface l.group)) (hK : IsCompact K)
    (hReg : closure (interior K) = K)
    (hI : IsPathConnected (OrbitSurface.projection l.group ⁻¹' interior K))
    (hCharts : ∀ q ∈ frontier K, ∃ e : OpenPartialHomeomorph (OrbitSurface l.group) ℂ,
      q ∈ e.source ∧ e q = 0 ∧ ∀ y ∈ e.source, y ∈ K ↔ 0 ≤ (e y).im)
    (hCuffs : ∀ q ∈ frontier K, ∃ f : ClosedLoop (OrbitSurface l.group),
      f.Simple ∧ q ∈ f.trace ∧ f.trace ⊆ frontier K) :
    IsCompact (imageDomain l.group (coreDomain Γ) \ parabolicThinPart l.group (1 / 8)) := by
  classical
  let D := l.group
  let π := OrbitSurface.projection D
  let : PathConnectedSpace ℍ := Axial.CyclicCoordinates.planeCoordinates.symm.pathConnectedSpace
  let : PathConnectedSpace (OrbitSurface D) :=
    (OrbitSurface.projection_surjective D).pathConnectedSpace (OrbitSurface.continuous_projection D)
  obtain ⟨o,ho⟩ := hI.nonempty
  have hoI : π o ∈ interior K := ho
  have hNon : K.Nonempty := ⟨π o,interior_subset hoI⟩
  let J := ConnectedComponents (Kᶜ : Set (OrbitSurface D))
  let : Finite J := finite_exterior_components_of_compact_halfplane_charts K hK hNon hCharts
  have hFind (j : J) : ∃ (y : ↥(Kᶜ : Set (OrbitSurface D))) (x : ℍ),
      (y : J) = j ∧ x ∈ (π ⁻¹' K)ᶜ ∧
      let V := connectedComponentIn (π ⁻¹' K)ᶜ x
      HasCompactOrCyclicExteriorGeometry Γ l (closure V) ∧
        π '' V = connectedComponentIn Kᶜ y.val := by
    obtain ⟨y,hy⟩ := ConnectedComponents.surjective_coe j
    obtain ⟨q,hq,hqy⟩ := outside_component_reaches_frontier hK.isClosed hNon y
    obtain ⟨f,hf,hqf,hfsub⟩ := hCuffs q hq
    obtain ⟨x,hx,hfP,hGeom⟩ := original_simple_cuff_gives_exterior_lift Γ l hnc
      K hK.isClosed hReg hI.isConnected.isPreconnected hCharts o hoI f hf hfsub
    let V := connectedComponentIn (π ⁻¹' K)ᶜ x
    have hPr : π '' V = connectedComponentIn Kᶜ (π x) :=
      projection_image_open_connectedComponentIn D Kᶜ hK.isClosed.isOpen_compl x hx
    have hqx : q ∈ closure (connectedComponentIn Kᶜ (π x)) := by
      rw [←hPr]
      apply image_closure_subset_closure_image (OrbitSurface.continuous_projection D)
      exact image_mono frontier_subset_closure (hfP hqf)
    obtain ⟨e,he,heq,hModel⟩ := hCharts q hq
    exact ⟨y,x,hy,hx,hGeom,hPr.trans (exterior_component_eq_of_shared_contact
      hqx hqy e he heq hModel)⟩
  choose y x hy hx hGeo hPr using hFind
  let V (j : J) := connectedComponentIn (π ⁻¹' K)ᶜ (x j)
  let U (j : J) := closure (V j)
  refine original_core_compact_truncation_of_finite_exterior_lifts Γ l hnc o K hK U
    (fun _ => isClosed_closure) ?_ hGeo ?_
  · intro j g hg
    have hSub : U j ⊆ (π ⁻¹' interior K)ᶜ :=
      closure_minimal ((connectedComponentIn_subset _ _).trans
        (compl_subset_compl.mpr (preimage_mono interior_subset)))
        (isOpen_interior.preimage (OrbitSurface.continuous_projection D)).isClosed_compl
    have hOut := hSub hg
    let δ : D := l.equivalence.symm g
    have hSame : g • o = δ • o := by
      change g.val • o = δ.val • o
      rw [←l.equivalence.apply_symm_apply g,←l.projects δ]
      rfl
    apply hOut
    change π (g • o) ∈ interior K
    rw [hSame]
    change OrbitSurface.projection D (δ • o) ∈ interior K
    rw [OrbitSurface.projection_smul D δ o]
    exact hoI
  · intro p hp
    let w : ↥(Kᶜ : Set (OrbitSurface D)) := ⟨p,hp⟩
    let j : J := w
    have hyw : y j ∈ connectedComponent w := (ConnectedComponents.coe_eq_coe').mp (hy j)
    have hwy : w ∈ connectedComponent (y j) := connectedComponent_eq hyw ▸ mem_connectedComponent
    have hComp : p ∈ connectedComponentIn Kᶜ (y j).val := by
      rw [connectedComponentIn_eq_image (y j).property]
      exact ⟨w,hwy,rfl⟩
    apply mem_iUnion.mpr
    exact ⟨j,image_mono subset_closure ((hPr j).symm ▸ hComp)⟩

end WP.V5.Stage1.FGCore
