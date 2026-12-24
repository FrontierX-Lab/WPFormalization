import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedCompletionMarkedPieces
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedCompletionNativeCoarsening
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphMarkedGeometry
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawGenus
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawCuspIncidence
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativeChambers
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphGenus

/-! Read the original physical groups and the full actual incidence
descriptor from the cofinite completion of mixed chamber sewing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.ActualCutFibre
open WP.V5.GenuineChildCut WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)
  {a k r : ℕ} (D : MulticurveCutData (a+k) r)

local notation "C" => mixedChamberCofiniteCompletion D
local notation "old" => Fin.castAdd k

/-- The exact cofinite sewing and its native cut need only the actual
marked two-cusp pants used at the newly attached positive boundaries. -/
theorem original_mixed_chambers_native_completion_descriptor_rooted_of_two_cusp_pants
    (hPants : HasMarkedTwoCuspPants W)
    (st : ∀ c : Fin D.components, WP.Stable (D.genus c) (D.boundaryCount c))
    (hConn : D.ConnectedWithin Finset.univ) (x : PositiveLengths r) (L : PositiveLengths k)
    (rho : ∀ c : Fin D.components, BorderedWP.MarkedRepresentation
      (W.typeData (D.genus c) (D.boundaryCount c) (st c)).referencePeripheral
      (originalMixedPieceLengths D x.val L.val c))
    (twist : Fin r → ℝ) (root : Fin D.components) :
    ∃ (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
      (hDisc : DiscreteTopology l.group) (hFree : IsCancelSMul l.group ℍ),
      letI := hDisc
      letI := hFree
      ∃ (κ : Fin (r+k) → Classes.Primitive l.group) (hi : Injective κ)
        (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
          (Ico 0 (Classes.length l.group (κ e))))
        (hd : ∀ e j, e ≠ j → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ j)))
        (hf : OrbitSurface.area l.group univ ≠ ⊤) (β : Fin (a+(k+k)) ≃ ParabolicCuspClass l.group)
        (E : (C).Isomorphism (cutData l.group κ hi hs hd hf β))
        (q : Fin (C).components → PSL2),
        q (old root) = 1 ∧
        (∀ e : Fin r, Classes.length l.group (κ (Fin.castAdd k e)) = x.val e) ∧
        (∀ e : Fin k, Classes.length l.group (κ (Fin.natAdd r e)) = L.val e) ∧
        ∀ c : Fin D.components, ∃ (z : ℍ) (hz : z ∈ cutOpen l.group (orderedCut l.group κ)),
          componentEquiv l.group κ hi hs hd hf β (factoryVertex l.group (orderedCut l.group κ) z hz) =
            E.vertexEquiv (old c) ∧
          Deck (cutSurface Γ.val l (orderedCut l.group κ) z) =
            (Deck (BorderedWP.markedImage (rho c))).map (MulAut.conj (q (old c))).toMonoidHom := by
  let T := completion_piece_stable D st
  let x' : PositiveLengths (r+k) := ⟨mixedChamberCompletionEdgeLengths x.val L.val,
    mixedChamberCompletionEdgeLengths_pos x.val L.val x.property L.property⟩
  let t' : Fin (r+k) → ℝ := Fin.append twist (fun _ : Fin k => 0)
  obtain ⟨sigma,hOld⟩ := exists_mixed_completion_marked_pieces_of_two_cusp_pants D W hPants st x L rho
  let F := actual_prescribed_graph_frames W (C) T x' sigma t'
  have hConn' := mixed_chamber_cofinite_completion_connected D hConn
  obtain ⟨q,hq,hPaths,Γ,cut,hDeck,_,_,hSimple,hCut,X,P,hX,hP⟩ :=
    actual_prescribed_cofinite_parent_marked_geometry_of_original_children (W₀ := W)
      (D := C) (st := T) (x := x') (ρ := sigma) (τ := t') hConn' (old root)
  let l := surfaceLift Γ.val
  let hDisc := lift_discrete (Deck Γ.val) l
  letI : DiscreteTopology l.group := hDisc
  letI : IsCancelSMul (Deck Γ.val) ℍ :=
    native_free_of_torsionFree (Deck Γ.val) Γ.val.property.2
  let hFree := lift_free (Deck Γ.val) l
  letI : IsCancelSMul l.group ℍ := hFree
  let κ := prescribedNativeTuple Γ.val l cut
  let K := orderedCut l.group κ
  obtain ⟨hi,hs,hd⟩ := prescribedNativeTuple_simple_disjoint Γ.val l cut hSimple
  let hf := original_lift_area_ne_top Γ l
  let β := peripheralCuspClassEquiv Γ.val l P
  have hAxes := F.downstairsCut_eq_projectedSideAxes q Γ.val cut
    (fun e => (hCut e).2.1) (fun e => (hCut e).2.2)
  let V := F.prescribedRawCutVertexEquiv_of_original_children Γ.val l cut q hSimple hDeck hPaths
    hAxes (old root) X (fun i => (hX i).1) hi hs hd hf β
  obtain ⟨flip,hEdge⟩ := F.prescribedRawCut_edge_eq_of_original_children Γ.val l cut q hSimple hDeck
    hPaths (fun e => (hCut e).2.1) hAxes (old root) X (fun i => (hX i).1) hi hs hd hf β
  have hCusp (j : Fin (a+(k+k))) : V ((C).cuspVertex j) = (cutData l.group κ hi hs hd hf β).cuspVertex j :=
    F.prescribedRawCut_cusp_eq_of_original_children q Γ.val l cut hSimple hDeck hPaths hAxes
      (old root) X (fun i => (hX i).1) hi hs hd hf P hP β (fun _ => rfl) j
  have hGenus := F.prescribedRawCut_genus_eq_of_incidence_of_original_children Γ.val l cut q
    hSimple hDeck hPaths hAxes (old root) X (fun i => (hX i).1) hi hs hd hf β flip hCusp hEdge
  let E : (C).Isomorphism (cutData l.group κ hi hs hd hf β) := ⟨V,flip,hGenus,hCusp,hEdge⟩
  have hLen (e : Fin (r+k)) : Classes.length l.group (κ e) = x'.val e :=
    (prescribedNativeTuple_length Γ.val l cut e).trans (hCut e).1
  refine ⟨Γ,l,hDisc,hFree,κ,hi,hs,hd,hf,β,E,q,hq,?_,?_,?_⟩
  · intro e
    simpa only [x',mixedChamberCompletionEdgeLengths,Fin.append_left] using hLen (Fin.castAdd k e)
  · intro e
    simpa only [x',mixedChamberCompletionEdgeLengths,Fin.append_right] using hLen (Fin.natAdd r e)
  · intro c
    let d := old c
    obtain ⟨z,hz⟩ := componentRegion_nonempty Γ.val cut (X d)
    have hzK : z ∈ cutOpen l.group K := (prescribedNativeTuple_cutOpen Γ.val l cut).symm ▸ hz.1
    refine ⟨z,hzK,?_ ,?_⟩
    · exact (F.prescribedRawCutVertexEquiv_factoryVertex_of_original_children Γ.val l cut q hSimple
        hDeck hPaths hAxes (old root) X (fun i => (hX i).1) hi hs hd hf β d hz hzK).symm
    · rw [prescribedNativeTuple_cutSurface_group Γ.val l cut (X d) hz]
      have hGroup := (hX d).2.2
      change Deck (componentSurface Γ.val cut (X d)) =
        (Deck (BorderedWP.markedImage (sigma (old c)))).map
          (MulAut.conj (q (old c))).toMonoidHom at hGroup
      rwa [hOld c] at hGroup

include J in
/-- The original sewn pieces, the auxiliary waists and all coarse
components are read on one exact cofinite parent with the genuine
signed native cut, retaining each original placed subgroup. -/
theorem original_mixed_chambers_native_completion_descriptor_rooted
    (st : ∀ c : Fin D.components, WP.Stable (D.genus c) (D.boundaryCount c))
    (hConn : D.ConnectedWithin Finset.univ) (x : PositiveLengths r) (L : PositiveLengths k)
    (rho : ∀ c : Fin D.components, BorderedWP.MarkedRepresentation
      (W.typeData (D.genus c) (D.boundaryCount c) (st c)).referencePeripheral
      (originalMixedPieceLengths D x.val L.val c))
    (twist : Fin r → ℝ) (root : Fin D.components) :
    ∃ (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
      (hDisc : DiscreteTopology l.group) (hFree : IsCancelSMul l.group ℍ),
      letI := hDisc
      letI := hFree
      ∃ (κ : Fin (r+k) → Classes.Primitive l.group) (hi : Injective κ)
        (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
          (Ico 0 (Classes.length l.group (κ e))))
        (hd : ∀ e j, e ≠ j → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ j)))
        (hf : OrbitSurface.area l.group univ ≠ ⊤) (β : Fin (a+(k+k)) ≃ ParabolicCuspClass l.group)
        (E : (C).Isomorphism (cutData l.group κ hi hs hd hf β))
        (q : Fin (C).components → PSL2),
        q (old root) = 1 ∧
        (∀ e : Fin r, Classes.length l.group (κ (Fin.castAdd k e)) = x.val e) ∧
        (∀ e : Fin k, Classes.length l.group (κ (Fin.natAdd r e)) = L.val e) ∧
        ∀ c : Fin D.components, ∃ (z : ℍ) (hz : z ∈ cutOpen l.group (orderedCut l.group κ)),
          componentEquiv l.group κ hi hs hd hf β (factoryVertex l.group (orderedCut l.group κ) z hz) =
            E.vertexEquiv (old c) ∧
          Deck (cutSurface Γ.val l (orderedCut l.group κ) z) =
            (Deck (BorderedWP.markedImage (rho c))).map (MulAut.conj (q (old c))).toMonoidHom :=
  original_mixed_chambers_native_completion_descriptor_rooted_of_two_cusp_pants W D
    (hasMarkedTwoCuspPants_of_classicalBorderedSlices W J) st hConn x L rho twist root

#print axioms original_mixed_chambers_native_completion_descriptor_rooted

include J in
/-- The original sewn pieces, the auxiliary waists and all coarse
components are read on one exact cofinite parent with the genuine
signed native cut, retaining each original placed subgroup. -/
theorem original_mixed_chambers_native_completion_descriptor
    (st : ∀ c : Fin D.components, WP.Stable (D.genus c) (D.boundaryCount c))
    (hConn : D.ConnectedWithin Finset.univ) (x : PositiveLengths r) (L : PositiveLengths k)
    (rho : ∀ c : Fin D.components, BorderedWP.MarkedRepresentation
      (W.typeData (D.genus c) (D.boundaryCount c) (st c)).referencePeripheral
      (originalMixedPieceLengths D x.val L.val c))
    (twist : Fin r → ℝ) (root : Fin D.components) :
    ∃ (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
      (hDisc : DiscreteTopology l.group) (hFree : IsCancelSMul l.group ℍ),
      letI := hDisc
      letI := hFree
      ∃ (κ : Fin (r+k) → Classes.Primitive l.group) (hi : Injective κ)
        (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
          (Ico 0 (Classes.length l.group (κ e))))
        (hd : ∀ e j, e ≠ j → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ j)))
        (hf : OrbitSurface.area l.group univ ≠ ⊤) (β : Fin (a+(k+k)) ≃ ParabolicCuspClass l.group)
        (E : (C).Isomorphism (cutData l.group κ hi hs hd hf β))
        (q : Fin (C).components → PSL2),
        (∀ e : Fin r, Classes.length l.group (κ (Fin.castAdd k e)) = x.val e) ∧
        (∀ e : Fin k, Classes.length l.group (κ (Fin.natAdd r e)) = L.val e) ∧
        ∀ c : Fin D.components, ∃ (z : ℍ) (hz : z ∈ cutOpen l.group (orderedCut l.group κ)),
          componentEquiv l.group κ hi hs hd hf β (factoryVertex l.group (orderedCut l.group κ) z hz) =
            E.vertexEquiv (old c) ∧
          Deck (cutSurface Γ.val l (orderedCut l.group κ) z) =
            (Deck (BorderedWP.markedImage (rho c))).map (MulAut.conj (q (old c))).toMonoidHom := by
  obtain ⟨Γ,l,hDisc,hFree,κ,hi,hs,hd,hf,β,E,q,_,hX,hL,hC⟩ :=
    original_mixed_chambers_native_completion_descriptor_rooted W J D st hConn x L rho twist root
  exact ⟨Γ,l,hDisc,hFree,κ,hi,hs,hd,hf,β,E,q,hX,hL,hC⟩

#print axioms original_mixed_chambers_native_completion_descriptor

end WP.V5.BoundaryRelabelProposal
