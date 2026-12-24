import Papers.WP.Proof.Local.DisjointCarriers.PrescribedTrivalentPieceMarking
import Papers.WP.Proof.Local.DisjointCarriers.ReferencePantsGraphMarkedGeometry
import Papers.WP.Proof.Local.DisjointCarriers.ReferenceNativeMarkedDescriptor
import Papers.WP.Proof.Local.GenuineCutModuli.ReferencePantsOfActualCut

/-! Complete cofinite reference pants of every stable type from actual sewn
trinions, with the original simple curves and their prescribed lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.MarkedReference
open WP.V5.Local.Joint WP.V5.Local.CutTree WP.V5.Stage1.CoherentLift
open WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut

/-- The complete oriented reference can be chosen with every original
internal cuff length prescribed. The deck group, cusp labels, complement
topology, and single-cuff presentations belong to the same actual surface. -/
theorem exists_actual_reference_pants_with_cuff_lengths
    (g n : ℕ) (h : Stable g n)
    (x : PositiveLengths (pantsDimension g n)) (τ : Fin (pantsDimension g n) → ℝ) :
    ∃ (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val n) (D : ReferencePants R P g),
      ∀ i, (D.axis i).period = x.val i := by
  classical
  by_cases hNonempty : Nonempty (Fin (pantsDimension g n))
  · obtain ⟨i⟩ := hNonempty
    obtain ⟨D, _, hConn, hGenus, hThree, R, P, hPants, hPieces⟩ :=
      actual_marked_pants_graph_for_stable_type g n h x
    let ρ (c : Fin D.components) := Classical.choice (hPieces c)
    let A (c : Fin D.components) : ReferencePants R (P c) (D.genus c) :=
      (hGenus c).symm ▸ Classical.choice (hPants c)
    let F := actual_reference_pants_graph_frames D x P ρ τ
    obtain ⟨root, _⟩ := hConn.1
    obtain ⟨q, hRoot, hPaths⟩ := F.exists_placed_graph_identity_routes hConn root
    have hAtlas := ReferencePantsGraphFrames.actual_childCuffAtlas (ρ := ρ)
    obtain ⟨Γ, cut, hDeck, _, _, hSimple, hCut, C, Q, hCh, hP⟩ :=
      F.actual_cofinite_parent_marked_geometry q hAtlas root hRoot hPaths
    let l := classicalLift (Deck Γ.val) Γ.val.property.2
    let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Γ.val) Γ.val.property.2
    let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Γ.val) Γ.val.property.2
    let hf := actual_reference_native_finite_area Γ l
    let hNative := prescribedNativeTuple_simple_disjoint Γ.val l cut hSimple
    let β := peripheralCuspClassEquiv Γ.val l Q
    let K := cutData l.group (prescribedNativeTuple Γ.val l cut)
      hNative.1 hNative.2.1 hNative.2.2 hf β
    obtain ⟨T, _⟩ := F.exists_prescribed_native_marked_descriptor q Γ.val l cut C
      hDeck hSimple hPaths (fun e => (hCut e).2.1) (fun e => (hCut e).2.2)
      (fun c => (hCh c).1) root Q hP A hNative.1 hNative.2.1 hNative.2.2 hf
    have hGa (c : Fin K.components) : K.genus c = 0 ∧ K.boundaryCount c = 3 := by
      obtain ⟨v,rfl⟩ := T.vertexEquiv.surjective c
      refine ⟨(T.genus_eq v).trans (hGenus v), ?_⟩
      have hc := boundaryCount_eq_of_original_incidence D K T.vertexEquiv T.flip
        T.cusp_eq T.edge_eq v
      exact hc.symm.trans (hThree v)
    obtain ⟨Ref, hRef⟩ := exists_original_reference_pants_of_nonempty_trivalent_cut
      Γ l Q hf cut hSimple h i hGa
    exact ⟨Γ, Q, Ref, fun j => by rw [hRef]; exact (hCut j).1⟩
  · have hR : pantsDimension g n = 0 := by
      by_contra hpos
      exact hNonempty ⟨⟨0, Nat.pos_of_ne_zero hpos⟩⟩
    have hType : g = 0 ∧ n = 3 := by
      unfold pantsDimension at hR
      unfold Stable at h
      omega
    obtain ⟨rfl, rfl⟩ := hType
    obtain ⟨R, P, ⟨D⟩⟩ := exists_actual_ideal_trinion_reference_pants
    exact ⟨R, P, D, fun i => (hNonempty ⟨i⟩).elim⟩

end WP.V5.Stage1.DisjointCarriers
