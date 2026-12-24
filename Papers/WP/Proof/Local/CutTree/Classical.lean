import Papers.WP.Proof.Local.CutTree.NativeDualTree
import Papers.WP.Proof.Local.ConformalWitness.CompactTopology.NativeCover
import Mathlib.Topology.Connected.LocallyPathConnected

/-! Independently classical cut/graph-of-spaces inputs on FIXED actual
components, graph and deck action. Sources and derived geodesic specializations
are recorded in SOURCES.md. No short tuple, supporting-component choice,
common carrier coset, slot, bound, or statistical conclusion is an input. -/

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Local.CutTree.Classical
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)

/-- Scott--Wall Section4, printed166--169, Theorem4.3, specialized to the
graph of spaces obtained by cutting along the actual essential two-sided
geodesic multicurve. Its vertex and edge groups are the actual component and
boundary groups, with the actual deck inclusions. -/
theorem dual_cut_tree (hsimple : IsSimpleCut Gamma cut) :
    (dualGraph Gamma cut).IsTree ∧
      (∀ (g : Deck Gamma) (c d : Vertex Gamma cut),
        (dualGraph Gamma cut).Adj (componentAction Gamma cut g c) (componentAction Gamma cut g d) ↔
          (dualGraph Gamma cut).Adj c d) ∧
      TreeActions.WithoutInversions (dualGraph Gamma cut) (componentAction Gamma cut) ∧
      (∀ c d, (dualGraph Gamma cut).Adj c d →
        ∃ i : Fin m, ∃ g : Deck Gamma,
          edgeStabilizer Gamma cut c d = Subgroup.zpowers (g * (cut i).deck * g⁻¹)) ∧
      (∀ L : LiftedWall Gamma cut, ∃ c d : Vertex Gamma cut, c ≠ d ∧
        L.val ⊆ frontier (componentRegion Gamma cut c) ∧
        L.val ⊆ frontier (componentRegion Gamma cut d) ∧
        wallStabilizer Gamma cut L = edgeStabilizer Gamma cut c d) := by
  exact ⟨native_dualGraph_isTree Gamma cut hsimple,
    native_dualGraph_adj_equivariant Gamma cut,
    native_dualGraph_withoutInversions Gamma cut hsimple,
    native_edge_stabilizer_primitive Gamma cut hsimple,
    native_wall_has_adjacent_edge Gamma cut hsimple⟩

private theorem isCompact_nativeTrace (a : PSLAxis Gamma) : IsCompact (pslAxisTrace Gamma a) := by
  let f : ℝ → OrbitSurface Gamma := projection Gamma ∘ a.axis
  have hPeriodic : Function.Periodic f a.period := by
    intro t
    change projection Gamma (a.axis (t + a.period)) = projection Gamma (a.axis t)
    rw [← a.translates]
    exact projection_smul Gamma a.deck (a.axis t)
  have hImage : range f = f '' Icc 0 a.period := by
    apply Subset.antisymm
    · rintro _ ⟨t,rfl⟩
      obtain ⟨r,n,hr,ht⟩ := axis_parameter_period_reduction a.period t a.period_pos
      refine ⟨r,⟨hr.1,hr.2.le⟩,?_⟩
      have hn := hPeriodic.zsmul n r
      rwa [zsmul_eq_mul, ← ht, eq_comm] at hn
    · exact image_subset_range _ _
  rw [show pslAxisTrace Gamma a = range f by
    change projection Gamma '' range a.axis = _
    rw [Set.range_comp], hImage]
  exact isCompact_Icc.image ((continuous_projection Gamma).comp a.isometry.continuous)

private theorem isClosed_downstairsCut : IsClosed (downstairsCut Gamma cut) := by
  let := WP.V5.Local.ConformalWitness.CompactTopology.native_t2Space Gamma
  exact isClosed_iUnion_of_finite (fun i => (isCompact_nativeTrace Gamma (cut i)).isClosed)

private theorem cutPoint_locallyPathConnected : LocallyPathConnectedSpace (CutPoint Gamma cut) := by
  exact (((isClosed_downstairsCut Gamma cut).preimage (continuous_projection Gamma)).isOpen_compl).locallyPathConnectedSpace

private theorem downstairsPoint_locallyPathConnected :
    LocallyPathConnectedSpace (DownstairsPoint Gamma cut) := by
  let : LocallyPathConnectedSpace (OrbitSurface Gamma) :=
    (isOpenQuotientMap_projection Gamma).isQuotientMap.locallyPathConnectedSpace
  exact (isClosed_downstairsCut Gamma cut).isOpen_compl.locallyPathConnectedSpace

/-- Scott--Wall Lemma3.12, printed161, and its universal-cover case:
actual lifted components above the SAME downstairs component form one
deck orbit. This contains no assertion about a based short tuple. -/
theorem downstairs_component_orbit (_hsimple : IsSimpleCut Gamma cut)
    (c d : Vertex Gamma cut) :
    downstairsComponent Gamma cut c = downstairsComponent Gamma cut d ↔
      ∃ g : Deck Gamma, componentAction Gamma cut g c = d := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe d
  constructor
  · intro h
    let := downstairsPoint_locallyPathConnected Gamma cut
    have hjoin : Joined (projectCutPoint Gamma cut x) (projectCutPoint Gamma cut y) := by
      change ConnectedComponents.mk (projectCutPoint Gamma cut x) =
        ConnectedComponents.mk (projectCutPoint Gamma cut y) at h
      have hp := ConnectedComponents.coe_eq_coe'.mp h.symm
      rw [← pathComponent_eq_connectedComponent] at hp
      exact hp
    let p := hjoin.somePath
    let q : C(unitInterval, OrbitSurface Gamma) :=
      ⟨fun t => (p t).val, continuous_subtype_val.comp p.continuous⟩
    have hq0 : q 0 = projection Gamma x.val := congrArg Subtype.val p.source
    let cov := WP.V5.Local.ConformalWitness.CompactTopology.projection_isCoveringMap Gamma
    let F := cov.liftPath q x.val hq0
    have hF (t : unitInterval) : projection Gamma (F t) = q t :=
      congrFun (cov.liftPath_lifts q x.val hq0) t
    have hFC (t : unitInterval) : F t ∈ cutOpen Gamma cut := by
      change projection Gamma (F t) ∉ downstairsCut Gamma cut
      rw [hF t]
      exact (p t).property
    let f (t : unitInterval) : CutPoint Gamma cut := ⟨F t,hFC t⟩
    have hf : Continuous f := F.continuous.subtype_mk hFC
    have hx : f 0 = x := Subtype.ext (cov.liftPath_zero q x.val hq0)
    have hy : projection Gamma (F 1) = projection Gamma y.val :=
      (hF 1).trans (congrArg Subtype.val p.target)
    obtain ⟨g,hg⟩ := (projection_eq_iff Gamma (F 1) y.val).mp hy
    have he : pointMove Gamma cut g (f 1) = y := Subtype.ext hg
    have hcomp : ConnectedComponents.mk (f 1) = ConnectedComponents.mk x := by
      apply ConnectedComponents.coe_eq_coe'.mpr
      apply (isPreconnected_range hf).subset_connectedComponent
      · exact ⟨0,hx⟩
      · exact mem_range_self 1
    refine ⟨g,?_⟩
    rw [← hcomp, componentAction_mk, he]
  · rintro ⟨g,hg⟩
    rw [← hg, componentAction_mk]
    change ConnectedComponents.mk (projectCutPoint Gamma cut x) =
      ConnectedComponents.mk (projectCutPoint Gamma cut (pointMove Gamma cut g x))
    apply congrArg ConnectedComponents.mk
    apply Subtype.ext
    exact (projection_smul Gamma g x.val).symm

/-- Actual path-lifting form of the component pi_1 image, Scott--Wall
Lemma3.13, printed161. The projection of the path is a closed loop in the
same downstairs cut component; its genuine deck endpoint is g*z. -/
theorem component_stabilizer_lifted_loop (_hsimple : IsSimpleCut Gamma cut)
    (c : Vertex Gamma cut) (g : Deck Gamma) :
    g ∈ componentStabilizer Gamma cut c ↔
      ∃ z : ℍ, ∃ _hz : z ∈ componentRegion Gamma cut c,
        ∃ p : Path z ((g : PSL2) • z), ∀ t, p t ∈ componentRegion Gamma cut c := by
  constructor
  · intro h
    obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe c
    have hp := ConnectedComponents.coe_eq_coe'.mp
      ((componentAction_mk Gamma cut g z).symm.trans ((mem_componentStabilizer_iff _ _ _ _).mp h))
    let := cutPoint_locallyPathConnected Gamma cut
    rw [← pathComponent_eq_connectedComponent] at hp
    have hjoin : Joined z (pointMove Gamma cut g z) := hp
    let p := hjoin.somePath
    have hP (t : unitInterval) : ConnectedComponents.mk (p t) = ConnectedComponents.mk z := by
      apply ConnectedComponents.coe_eq_coe'.mpr
      exact (isPreconnected_range p.continuous).subset_connectedComponent ⟨0,p.source⟩ (mem_range_self t)
    exact ⟨z.val,⟨z.property,rfl⟩,p.map continuous_subtype_val,
      fun t => ⟨(p t).property,hP t⟩⟩
  · rintro ⟨z,hz,p,hp⟩
    let f (t : unitInterval) : CutPoint Gamma cut := ⟨p t,(hp t).1⟩
    have hf : Continuous f := p.continuous.subtype_mk _
    have h0 : f 0 = ⟨z,hz.1⟩ := Subtype.ext p.source
    have h1 : f 1 = pointMove Gamma cut g ⟨z,hz.1⟩ := Subtype.ext p.target
    apply component_fixed_of_point Gamma cut g c ⟨z,hz.1⟩ hz.2
    rw [← h1, ← hz.2]
    apply ConnectedComponents.coe_eq_coe'.mpr
    exact (isPreconnected_range hf).subset_connectedComponent ⟨0,h0⟩ (mem_range_self 1)

end WP.V5.Local.CutTree.Classical
