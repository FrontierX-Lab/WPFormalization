import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphPeripherals
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphExactArea

/-! Original named seams, chambers, peripheral generators and area all
belong to one common prescribed cofinite parent and one placement. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.GenuineChildCut WP.V5.Local.CutTree
open WP.V5.Local.CutNielsen WP.V5.Local.CoreCover WP.V5.Local.FN GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

/-- The actual complete parent, its chambers and labelled peripheral
system are obtained for the supplied common frames and placement. -/
theorem PrescribedGraphFrames.actual_cofinite_parent_marked_geometry
    (F : PrescribedGraphFrames W₀ D st x ρ τ)
    (q : Fin D.components → PSL2) (hAtlas : PrescribedGraphFrames.ChildCuffAtlas ρ)
    (root : Fin D.components) (hRoot : q root = 1)
    (hPaths : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1) :
  ∃ (Γ : CofiniteSurfaceGroup) (cut : Fin r → PSLAxis Γ.val),
    Deck Γ.val = GraphSeam.generated (F.nativeAlgebra q) ∧
    coreDomain (Deck Γ.val) = univ ∧
    area Γ.val univ = ∑ i, BorderedWP.convexCoreArea (BorderedWP.markedImage (ρ i)) ∧
    IsSimpleCut Γ.val cut ∧
    (∀ e, (cut e).period = x.val e ∧ range (cut e).axis = F.placedAxis q (e,1) ∧
      projection Γ.val '' F.placedAxis q (e,0) = pslAxisTrace Γ.val (cut e)) ∧
    ∃ (C : Fin D.components → Vertex Γ.val cut) (P : PeripheralSystem Γ.val n),
      (∀ i, componentRegion Γ.val cut (C i) = PrescribedGraphFrames.placedInterior (ρ := ρ) q i ∧
        closure (componentRegion Γ.val cut (C i)) =
          PrescribedGraphFrames.placedClosedCore (ρ := ρ) q i ∧
        Deck (componentSurface Γ.val cut (C i)) = (F.nativeAlgebra q).group i) ∧
      ∀ j, (P.generator j : PSL2) = PrescribedGraphFrames.placedCuspDeck (ρ := ρ) q j := by
  obtain ⟨Γ,hDeck,hCore,_hCover,cut,hCut,hDisj⟩ :=
    F.actual_cofinite_parent_and_waists q hAtlas root hRoot hPaths
  have hSimple : IsSimpleCut Γ.val cut := ⟨fun e => (hCut e).2.2.1,hDisj⟩
  have hAxes := F.downstairsCut_eq_projectedSideAxes q Γ.val cut
    (fun e => (hCut e).2.1) (fun e => (hCut e).2.2.2)
  have hArea := F.original_parent_area_eq_sum_prescribed_core_areas_of_child_atlas q Γ.val hDeck hPaths hAtlas root
  choose C hC using F.exists_prescribed_chamber_of_child_atlas q Γ.val cut hDeck hPaths hAxes hAtlas
  obtain ⟨P,hP⟩ := F.exists_original_parent_peripheral_system_of_child_atlas q Γ.val cut hDeck hPaths hAxes hAtlas root hSimple
  refine ⟨Γ,cut,hDeck,hCore,hArea,hSimple,?_,C,P,?_,hP⟩
  · intro e
    exact ⟨(hCut e).1,(hCut e).2.1,(hCut e).2.2.2⟩
  · intro i
    exact ⟨hC i,hC i ▸ PrescribedGraphFrames.placedInterior_closure (ρ := ρ) q i,
      F.original_component_group_eq_placed q Γ.val cut hDeck hPaths i (C i) (hC i)⟩

/-- All prescribed pieces and labelled ends of one actual cofinite
parent. The named seam axes and cusp generators come from the same
original placement, and the actual chamber groups are the conjugated
prescribed pieces. -/
theorem actual_prescribed_cofinite_parent_marked_geometry_of_child_atlas
    (hAtlas : PrescribedGraphFrames.ChildCuffAtlas ρ) (hConn : D.ConnectedWithin Finset.univ)
    (root : Fin D.components) :
    let F := actual_prescribed_graph_frames W₀ D st x ρ τ
    ∃ (q : Fin D.components → PSL2), q root = 1 ∧
      (∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1) ∧
      ∃ (Γ : CofiniteSurfaceGroup) (cut : Fin r → PSLAxis Γ.val),
        Deck Γ.val = GraphSeam.generated (F.nativeAlgebra q) ∧
        coreDomain (Deck Γ.val) = univ ∧
        area Γ.val univ = ∑ i, BorderedWP.convexCoreArea (BorderedWP.markedImage (ρ i)) ∧
        IsSimpleCut Γ.val cut ∧
        (∀ e, (cut e).period = x.val e ∧ range (cut e).axis = F.placedAxis q (e,1) ∧
          projection Γ.val '' F.placedAxis q (e,0) = pslAxisTrace Γ.val (cut e)) ∧
        ∃ (C : Fin D.components → Vertex Γ.val cut) (P : PeripheralSystem Γ.val n),
          (∀ i, componentRegion Γ.val cut (C i) = PrescribedGraphFrames.placedInterior (ρ := ρ) q i ∧
            closure (componentRegion Γ.val cut (C i)) =
              PrescribedGraphFrames.placedClosedCore (ρ := ρ) q i ∧
            Deck (componentSurface Γ.val cut (C i)) = (F.nativeAlgebra q).group i) ∧
          ∀ j, (P.generator j : PSL2) = PrescribedGraphFrames.placedCuspDeck (ρ := ρ) q j := by
  intro F
  obtain ⟨q,hRoot,hPaths⟩ := F.exists_placed_graph_identity_routes hConn root
  exact ⟨q,hRoot,hPaths,F.actual_cofinite_parent_marked_geometry q hAtlas root hRoot hPaths⟩

theorem actual_prescribed_cofinite_parent_marked_geometry
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (hConn : D.ConnectedWithin Finset.univ)
    (root : Fin D.components) :
    let F := actual_prescribed_graph_frames W₀ D st x ρ τ
    ∃ (q : Fin D.components → PSL2), q root = 1 ∧
      (∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1) ∧
      ∃ (Γ : CofiniteSurfaceGroup) (cut : Fin r → PSLAxis Γ.val),
        Deck Γ.val = GraphSeam.generated (F.nativeAlgebra q) ∧
        coreDomain (Deck Γ.val) = univ ∧
        area Γ.val univ = ∑ i, BorderedWP.convexCoreArea (BorderedWP.markedImage (ρ i)) ∧
        IsSimpleCut Γ.val cut ∧
        (∀ e, (cut e).period = x.val e ∧ range (cut e).axis = F.placedAxis q (e,1) ∧
          projection Γ.val '' F.placedAxis q (e,0) = pslAxisTrace Γ.val (cut e)) ∧
        ∃ (C : Fin D.components → Vertex Γ.val cut) (P : PeripheralSystem Γ.val n),
          (∀ i, componentRegion Γ.val cut (C i) = PrescribedGraphFrames.placedInterior (ρ := ρ) q i ∧
            closure (componentRegion Γ.val cut (C i)) =
              PrescribedGraphFrames.placedClosedCore (ρ := ρ) q i ∧
            Deck (componentSurface Γ.val cut (C i)) = (F.nativeAlgebra q).group i) ∧
          ∀ j, (P.generator j : PSL2) = PrescribedGraphFrames.placedCuspDeck (ρ := ρ) q j :=
  actual_prescribed_cofinite_parent_marked_geometry_of_child_atlas (τ := τ)
    (fun i => hAtlas _ _ _ (ρ i)) hConn root

/-- The parent, original cut chambers and labelled peripheral system
are realized using the prescribed pieces themselves. -/
theorem actual_prescribed_cofinite_parent_marked_geometry_of_original_children
    (hConn : D.ConnectedWithin Finset.univ)
    (root : Fin D.components) :
    let F := actual_prescribed_graph_frames W₀ D st x ρ τ
    ∃ (q : Fin D.components → PSL2), q root = 1 ∧
      (∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1) ∧
      ∃ (Γ : CofiniteSurfaceGroup) (cut : Fin r → PSLAxis Γ.val),
        Deck Γ.val = GraphSeam.generated (F.nativeAlgebra q) ∧
        coreDomain (Deck Γ.val) = univ ∧
        area Γ.val univ = ∑ i, BorderedWP.convexCoreArea (BorderedWP.markedImage (ρ i)) ∧
        IsSimpleCut Γ.val cut ∧
        (∀ e, (cut e).period = x.val e ∧ range (cut e).axis = F.placedAxis q (e,1) ∧
          projection Γ.val '' F.placedAxis q (e,0) = pslAxisTrace Γ.val (cut e)) ∧
        ∃ (C : Fin D.components → Vertex Γ.val cut) (P : PeripheralSystem Γ.val n),
          (∀ i, componentRegion Γ.val cut (C i) = PrescribedGraphFrames.placedInterior (ρ := ρ) q i ∧
            closure (componentRegion Γ.val cut (C i)) =
              PrescribedGraphFrames.placedClosedCore (ρ := ρ) q i ∧
            Deck (componentSurface Γ.val cut (C i)) = (F.nativeAlgebra q).group i) ∧
          ∀ j, (P.generator j : PSL2) = PrescribedGraphFrames.placedCuspDeck (ρ := ρ) q j :=
  actual_prescribed_cofinite_parent_marked_geometry_of_child_atlas (τ := τ)
    (PrescribedGraphFrames.original_childCuffAtlas (ρ := ρ)) hConn root

#print axioms PrescribedGraphFrames.actual_cofinite_parent_marked_geometry

end WP.V5.Stage1.DisjointCarriers
