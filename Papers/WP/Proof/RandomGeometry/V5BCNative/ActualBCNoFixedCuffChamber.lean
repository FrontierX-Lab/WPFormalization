import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCSingleCuffChambers
import Papers.WP.Proof.Local.CutNielsen.VerifiedCore

/-! A genuine cofinite single-cuff tree cannot have a globally fixed
chamber: its other adjacent chamber has an actual core with interior. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups Convex

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover
open WP.V5.Local.CutNielsen WP.V5.Local.BorderedSource WP.V5.Local.ClusterHulls
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.FiniteCut

private theorem bc_cut_line_closed_convex (Γ : SurfaceGroup) (a : PSLAxis Γ) :
    IsClosed (FN.axisWall a) ∧ geodesicallyConvex (FN.axisWall a) := by
  obtain ⟨f,_,hf⟩ := exists_affine_of_isLine (show IsLine (FN.axisWall a) from
    ⟨a.axis,a.isometry,rfl⟩)
  have he : FN.axisWall a = {z : ℍ | f (klein z) = 0} := Set.ext (fun z => (hf z).symm)
  refine ⟨he.symm ▸ isClosed_eq (f.continuous.comp continuous_klein) continuous_const,?_⟩
  intro b hb s t hs ht u hu
  have hB : Wbtw ℝ s u t := mem_segment_iff_wbtw.mp (by simpa only [segment_eq_uIcc] using hu)
  have hD : dist (b s) (b u) + dist (b u) (b t) = dist (b s) (b t) := by
    simpa only [hb.dist_eq] using dist_add_dist_eq_iff.mpr hB
  have hm := metric_between_mem_klein_segment _ _ _ hD
  have h₀ : f (klein (b s)) = 0 := (hf _).mpr hs
  have h₁ : f (klein (b t)) = 0 := (hf _).mpr ht
  have hImg : f (klein (b u)) ∈ f.toAffineMap '' segment ℝ (klein (b s)) (klein (b t)) :=
    mem_image_of_mem _ hm
  rw [image_segment] at hImg
  change f (klein (b u)) ∈ segment ℝ (f (klein (b s))) (f (klein (b t))) at hImg
  rw [h₀,h₁,segment_same,mem_singleton_iff] at hImg
  exact (hf _).mp hImg

/-- Every genuine chamber's stabilizer contains more than the primitive
wall powers, in the original cofinite geometry. -/
theorem actual_bc_cut_chamber_stabilizer_not_only_cuff (Γ : SurfaceGroup)
    (a : PSLAxis Γ) (hSimple : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period))
    (Q : QuotientGeometrySpecification Γ) (hCo : IsCofinite Γ)
    (c : Vertex Γ (fun _ : Fin 1 => a)) :
    ¬ WP.V5.Local.CutTree.componentStabilizer Γ (fun _ : Fin 1 => a) c ≤
      Subgroup.zpowers a.deck := by
  let cut := fun _ : Fin 1 => a
  let H := (componentSurface Γ cut c).val.group
  have hs : IsSimpleCut Γ cut := by
    refine ⟨fun _ => hSimple,?_⟩
    exact fun i j h => (h (Subsingleton.elim i j)).elim
  intro h
  have hAx : axialUnion H ⊆ FN.axisWall a := by
    intro z hz
    obtain ⟨b,hb⟩ := mem_iUnion.mp hz
    obtain ⟨hAx,hbZ⟩ := mem_iUnion.mp hb
    have hb' : (b : PSL2) ∈
        (WP.V5.Local.CutTree.componentStabilizer Γ cut c).map (Deck Γ).subtype := b.property
    obtain ⟨d,hd,he⟩ := Subgroup.mem_map.mp hb'
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (h hd)
    have hB : (b : PSL2) = (a.deck : PSL2) ^ n := by
      rw [←he,←hn,map_zpow]
      rfl
    have hn' : n ≠ 0 := by
      intro hn'
      rw [hn',zpow_zero] at hB
      exact axial_ne_one hAx hB
    rw [hB,bc_axial_powers_axisSet _ a.axis a.isometry _ a.period_pos a.translates n hn'] at hbZ
    exact hbZ
  obtain ⟨hClosed,hConv⟩ := bc_cut_line_closed_convex Γ a
  have hCore : coreDomain H ⊆ FN.axisWall a := hull_minimal _ _ hClosed hConv hAx
  obtain ⟨z,hZ⟩ := componentRegion_nonempty Γ cut c
  have hc : z ∈ coreDomain H := by
    rw [coreDomain_eq_componentClosure Γ cut c hs hCo Q]
    exact subset_closure hZ
  have hW := hCore hc
  let L := originalLiftedWall Γ cut 0 1
  have hL : L.val = FN.axisWall a := by
    change (fun u : ℍ => ((1 : Deck Γ) : PSL2) • u) '' range a.axis = _
    simp only [Subgroup.coe_one,one_smul,image_id',FN.axisWall]
  exact (mem_cutOpen_iff_wallValue Γ cut z).mp hZ.1 L
    ((wallValue_eq_zero_iff Γ cut L z).mpr (hL.symm ▸ hW))

/-- The actual deck action on the original single-cuff tree has no global
fixed chamber. A global fixed side would reduce the other stabilizer to
the edge's cyclic subgroup. -/
theorem actual_bc_single_cuff_no_global_fixed_chamber (Γ : SurfaceGroup)
    (a : PSLAxis Γ) (D : CutSides a) (hSimple : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period))
    (Q : QuotientGeometrySpecification Γ) (hCo : IsCofinite Γ)
    (c : Vertex Γ (fun _ : Fin 1 => a)) :
    ¬ (∀ g : Deck Γ, componentAction Γ (fun _ : Fin 1 => a) g c = c) := by
  let cut := fun _ : Fin 1 => a
  intro h
  obtain ⟨_,_,_,_,_,_,hEdge⟩ := actual_single_cuff_tree_readout Γ a D hSimple
  have hF := bc_original_cuff_fixed_vertex_is_adjacent Γ a D hSimple c (h a.deck)
  rcases hF with hC | hC
  · let c' := actualSingleCutComponentEquiv Γ a D.right
    apply actual_bc_cut_chamber_stabilizer_not_only_cuff Γ a hSimple Q hCo c'
    intro d hd
    have hD : d ∈ edgeStabilizer Γ cut
        (actualSingleCutComponentEquiv Γ a D.left) c' :=
      ⟨hC ▸ h d,hd⟩
    rwa [hEdge, D.edgeCyclic] at hD
  · let c' := actualSingleCutComponentEquiv Γ a D.left
    apply actual_bc_cut_chamber_stabilizer_not_only_cuff Γ a hSimple Q hCo c'
    intro d hd
    have hD : d ∈ edgeStabilizer Γ cut c'
        (actualSingleCutComponentEquiv Γ a D.right) :=
      ⟨hd,hC ▸ h d⟩
    rwa [hEdge, D.edgeCyclic] at hD

end WP.V5.Brownian.BC.FiniteForestGeometry
