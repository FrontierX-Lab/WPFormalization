import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMixedMarkingFromReferencePants
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedTrivalentPieceMarking
import Papers.WP.Proof.Local.DisjointCarriers.ReferenceNativeMarkedDescriptor

/-! Actual mixed Fricke slices are nonempty from original trinion sewing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open WP.V5.Local.Joint WP.V5.Local.CutTree WP.V5.Local.CuspLabels WP.V5.CutComponentFamily
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut

/-- Construct the genuine ordered mixed slice by arranging actual trivalent
pieces. An auxiliary two-cusp piece closes each positive boundary, which
is then read back on the original principal marked chamber. -/
theorem exists_actual_ordered_reference_mixed_slice
    (R : CofiniteSurfaceGroup) {a k g : ℕ} (P : PeripheralSystem R.val (a + k))
    (pants : ReferencePants R P g) (L : PositiveLengths k) :
    Nonempty (BorderedWP.MarkedRepresentation P (Fin.append (fun _ : Fin a => 0) L.val)) := by
  obtain ⟨D, hCount, hConn, hGenus, hThree⟩ :=
    exists_prescribed_connected_pants_graph g (a + k) pants.stable
  let C := mixedChamberCofiniteCompletion D
  have hCGenus (c : Fin C.components) : C.genus c = 0 := by
    refine Fin.addCases ?_ ?_ c
    · intro j
      simpa [C, mixedChamberCofiniteCompletion] using hGenus j
    · exact completion_pants_genus D
  have hCThree (c : Fin C.components) : C.boundaryCount c = 3 := by
    refine Fin.addCases ?_ ?_ c
    · intro j
      exact (completion_original_boundaryCount D j).trans (hThree j)
    · exact completion_pants_boundaryCount D
  let r := pantsDimension g (a + k)
  let x : PositiveLengths r := ⟨fun _ => 1, fun _ => zero_lt_one⟩
  let X : PositiveLengths (r + k) :=
    ⟨mixedChamberCompletionEdgeLengths x.val L.val,
      mixedChamberCompletionEdgeLengths_pos x.val L.val x.property L.property⟩
  obtain ⟨R₃, P₃, hStock, hPieces⟩ := actual_marked_trivalent_pieces C hCThree X
  let ρ (c : Fin C.components) := Classical.choice (hPieces c)
  let S (c : Fin C.components) : ReferencePants R₃ (P₃ c) (C.genus c) :=
    (hCGenus c).symm ▸ Classical.choice (hStock c)
  let F := actual_reference_pants_graph_frames C X P₃ ρ (fun _ => 0)
  obtain ⟨root, _⟩ := hConn.1
  let root' : Fin C.components := Fin.castAdd k root
  obtain ⟨q, hRoot, hPaths⟩ := F.exists_placed_graph_identity_routes
    (mixed_chamber_cofinite_completion_connected D hConn) root'
  have hAtlas := ReferencePantsGraphFrames.actual_childCuffAtlas (ρ := ρ)
  obtain ⟨Γ, cut, hDeck, _, _, hSimple, hCuff, V, Q, hCh, hP⟩ :=
    F.actual_cofinite_parent_marked_geometry q hAtlas root' hRoot hPaths
  let l := classicalLift (Deck Γ.val) Γ.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck Γ.val) Γ.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck Γ.val) Γ.val.property.2
  let hf := actual_reference_native_finite_area Γ l
  let hNative := prescribedNativeTuple_simple_disjoint Γ.val l cut hSimple
  let β := peripheralCuspClassEquiv Γ.val l Q
  obtain ⟨E, _⟩ := F.exists_prescribed_native_marked_descriptor q Γ.val l cut V
    hDeck hSimple hPaths (fun i => (hCuff i).2.1) (fun i => (hCuff i).2.2)
    (fun c => (hCh c).1) root' Q hP S hNative.1 hNative.2.1 hNative.2.2 hf
  have hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components := by
    rw [Finset.sum_eq_zero (fun c _ => hGenus c), zero_add, hCount]
    have hSt := pants.stable
    unfold Stable at hSt
    dsimp only [r, pantsDimension]
    omega
  have hLength (i : Fin k) :
      Classes.length l.group (prescribedNativeTuple Γ.val l cut (Fin.natAdd r i)) = L.val i := by
    rw [prescribedNativeTuple_length, (hCuff _).1]
    exact Fin.append_right _ _ _
  obtain ⟨_, rho, _, _⟩ := native_mixed_completion_principal_mark D Γ l
    (prescribedNativeTuple Γ.val l cut) hNative.1 hNative.2.1 hNative.2.2 hf β
    hConn E root hEuler R P pants L.val hLength
  exact ⟨rho⟩

/-- An arbitrary original external length vector is realized without
changing a single boundary label, including empty positive or zero parts. -/
theorem exists_actual_reference_mixed_slice
    (R : CofiniteSurfaceGroup) {n g : ℕ} (P : PeripheralSystem R.val n)
    (pants : ReferencePants R P g) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    Nonempty (BorderedWP.MarkedRepresentation P L) := by
  classical
  let Z : Set (Fin n) := {i | L i = 0}
  let a := Fintype.card Z
  let K : Set (Fin n) := Zᶜ
  let k := Fintype.card K
  let e₀ := ((Fintype.equivFin Z).symm.sumCongr (Fintype.equivFin K).symm)
  let e : Fin (a + k) ≃ Fin n := finSumFinEquiv.symm.trans (e₀.trans (Equiv.sumCompl Z))
  let L' : PositiveLengths k :=
    ⟨fun i => L (((Fintype.equivFin K).symm i).val),
      fun i =>
        lt_of_le_of_ne (hL _) (Ne.symm (((Fintype.equivFin K).symm i).property))⟩
  have he : L ∘ e = Fin.append (fun _ : Fin a => 0) L'.val := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      change L ((Equiv.sumCompl Z) (e₀ (finSumFinEquiv.symm (Fin.castAdd k j)))) =
        Fin.append (fun _ : Fin a => 0) L'.val (Fin.castAdd k j)
      have hj : (finSumFinEquiv.symm (Fin.castAdd k j) : Fin a ⊕ Fin k) = Sum.inl j := by
        apply (finSumFinEquiv : Fin a ⊕ Fin k ≃ Fin (a + k)).injective
        rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_left]
      rw [hj,Fin.append_left]
      exact ((Fintype.equivFin Z).symm j).property
    · intro j
      change L ((Equiv.sumCompl Z) (e₀ (finSumFinEquiv.symm (Fin.natAdd a j)))) =
        Fin.append (fun _ : Fin a => 0) L'.val (Fin.natAdd a j)
      have hj : (finSumFinEquiv.symm (Fin.natAdd a j) : Fin a ⊕ Fin k) = Sum.inr j := by
        apply (finSumFinEquiv : Fin a ⊕ Fin k ≃ Fin (a + k)).injective
        rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_right]
      rw [hj,Fin.append_right]
      rfl
  obtain ⟨ρ⟩ := exists_actual_ordered_reference_mixed_slice R (reindexPeripheral P e)
    (reindexReferencePants P e pants) L'
  exact ⟨⟨ρ.val,unindexMixedAdmissible P e L ρ.val (he.symm ▸ ρ.property)⟩⟩

end WP.V5.BoundaryRelabelProposal
