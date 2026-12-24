import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeOriginalRejection
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeCanonicalRelativeEnds
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeConditionalPhysicalCatalogue

/-! A rejected original marked sample contributes an actual ordered
interior multicurve of the marked complement used by the K.11 integral. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set WP WP.External WP.RandomGeometry WP.Critical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.EndpointCuts
open WP.V5.Stage1.LeafNeighborhood WP.V5.Stage1.FermiCollar
open WP.V5.Critical.DisjointPants WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.MovingEdgeBoundaryCost
open scoped UpperHalfPlane MatrixGroups BigOperators Classical ENNReal

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u,v,w,uT} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (RG : MulticurveRestrictionGeometry G H T)
  {g n k : ℕ} (X : G.Moduli g n (fun _ => 0)) (S R : ℝ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

include RG in
/-- Each bad event of the original marked tuple gives a real one- or
two-cuff cut on its same marked complement. Its approached old label,
relative orbit, simplex constraint and fixed-boundary volume ratio agree
with the numerical families of (K.11). -/
theorem moving_edge_rejected_original_tuple_conditional_catalogue_witness
    (hg : 2 ≤ g) (hS : 0 ≤ S) (hR : 0 ≤ R)
    (p : OrderedTuple T (r:=k) X S)
    (hBad : ∃ i, ¬ originalMovingPantsGood AC Cuts (by omega : 1 ≤ g) X S l R
      ⟨p.val.val i,p.val.property.2 i⟩) :
    ∃ (hn : 2*k ≤ n) (o : PantsStarOrbit T g n k)
      (leaf : Fin k → Fin (T.cut o.val).components) (m : Fin 3)
      (q : T.Orbit g n (k+m.val)) (ι : Fin k ↪ Fin (k+m.val))
      (τ : Fin (k+m.val) → H.Primitive g n X) (hτ : T.orbitMem q X τ)
      (ho : T.orbitMem o.val X (τ ∘ ι))
      (U : ActualRelativePantsRoot (T.cut q) (T.cut o.val) ι leaf),
      0 < m.val ∧ (∀ j, τ (ι j) = p.val.val j) ∧
      let root := pantsLeafRoot (T.cut o.val) leaf U.marked
      let C := (Cuts.cut o.val X (τ ∘ ι) ho).piece root
      let New := {e : Fin (k+m.val) // e ∉ range ι}
      ∃ γ : New → C.model.curves.Primitive,
        Function.Injective γ ∧
        (∀ e, C.primitiveProjection (γ e) = A.primitiveEquiv g n X (τ e.val) ∧
          C.model.curves.length (γ e) = H.length (τ e.val) ∧
          SimpleTrace C.model (γ e) ∧ C.model.curves.trace (γ e) ⊆ intrinsicInterior C.model) ∧
        Pairwise (fun e f => Disjoint (C.model.curves.trace (γ e)) (C.model.curves.trace (γ f))) ∧
        C.point '' (intrinsicInterior C.model \ ⋃ e : New, C.model.curves.trace (γ e)) =
          ⋃ a : {a : Fin (T.cut q).components // U.gluing.vertexMap a = root},
            pruningPieceInterior (Cuts.cut q X τ hτ) a.val ∧
        let c := U.gluing.vertexMap U.vertex
        let ν := Fintype.card (RefinedComponent.Edge U.gluing c)
        let hr : k ≤ n-k := by omega
        ν = m.val ∧ (∑ e, RefinedComponent.newLength U.gluing c (fun t => H.length (τ t)) e) ≤ 4*(S+(2*R+1)) ∧
        ∃ (hRoot : c = (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k+1))) (a : T.Orbit g (n-k) ν),
          let Z := pantsStarRelativeComplementLabels T o hn c hRoot
          Nonempty ((reindexRelativeEnds (RefinedComponent.descriptor U.gluing c) Z).Isomorphism (T.cut a)) ∧
          (Nonempty (NumericBadRoot (T.cut a) 1) ∨ cutOrbitHasFixedOldLeaf T a
            ⟨fun _ : Fin 1 => Fin.castLE hr U.marked,fun i j _ => Subsingleton.elim i j⟩) ∧
          ∀ y : Fin (k+m.val) → ℝ, (∀ i, 0 ≤ y i) →
            (T.cut q).volumeProduct G y / (T.cut o.val).volumeProduct G (y ∘ ι) =
              (∏ a', wpVolume G ((T.cut a).genus a') ((T.cut a).boundaryCount a')
                (markedLengths (T.cut a) (activeBoundaryLengths hr (y ∘ ι))
                  (RefinedComponent.newLength U.gluing c y) a')) /
              wpVolume G g (n-k) (activeBoundaryLengths hr (y ∘ ι)) := by
  obtain ⟨e,leaf,m,q,ι,τ,he,hLeaf,hτ,hRead,hLength,⟨U⟩⟩ :=
    moving_edge_rejected_original_tuple_relative_witness AC Cuts RG X S R l hg hS hR p hBad
  let f := pantsCutLabels (T.cut e) leaf hLeaf
  let o : PantsStarOrbit T g n k := ⟨e,f,⟨pantsCutStarIso (T.cut e) leaf hLeaf
    (T.cut_connected e) U.marked g (T.cut_euler e)⟩⟩
  have hn : 2*k ≤ n := by
    have hh := Fintype.card_le_of_injective f.val f.val.injective
    simp only [Fintype.card_prod,Fintype.card_fin] at hh
    omega
  have ho : T.orbitMem o.val X (τ ∘ ι) := by
    change T.orbitMem e X (τ ∘ ι)
    rw [show (τ ∘ ι) = p.val.val from funext hRead]
    exact he
  let c := U.gluing.vertexMap U.vertex
  have hG : (T.cut e).genus c = g := (congrArg (T.cut e).genus U.parent).trans <|
    pantsCut_genus_root (T.cut e) leaf hLeaf g (T.cut_connected e) U.marked (T.cut_euler e)
  let I := pantsOrbitLabelIso T o
  have hRoot : c = I.vertexEquiv (0 : Fin (k+1)) := by
    let j : Fin (k+1) := I.vertexEquiv.symm c
    have hj : I.vertexEquiv j = c := I.vertexEquiv.apply_symm_apply c
    have hEq := (I.genus_eq j).symm.trans ((congrArg (T.cut e).genus hj).trans hG)
    have hZero : j = (0 : Fin (k+1)) := by
      by_contra hne
      have h0 : (pantsCutGraph g n k (pantsOrbitLabel T o)).genus j = 0 := by
        simp only [pantsCutGraph,hne,ite_false]
      exact (by omega : g ≠ 0) (hEq.symm.trans h0)
    rw [←hj,hZero]
  obtain ⟨γ,hInj,hPhys,hDis,hPieces⟩ := moving_edge_original_complement_intrinsic_new_curves
    A T AC Cuts e q X τ hτ ι ho (by omega) U.gluing leaf hLeaf U.marked
  obtain ⟨hν,a,hIso,hMarker,hIntegrand⟩ := actual_pants_star_refined_complement_canonical_orbit T
    hg hn o q U.gluing U.vertex hRoot U.euler U.marked U.halfSide U.old_side U.new_incidence
  have hPos : 0 < m.val := by
    obtain ⟨_,v,_,_,_,hDegree⟩ := moving_edge_bounded_actual_root_conditional_marker (T.cut q) (T.cut e)
      U.gluing U.vertex (hG.symm ▸ hg) (T.cut_stable q U.vertex) U.euler
      U.marked U.halfSide U.old_side U.new_incidence
    let Q := RefinedComponent.descriptor U.gluing c
    have hh : 0 < CutGraphData.degree Q v := by
      rcases hDegree with h | ⟨h,_,_,_⟩
      · change CutGraphData.degree Q v = 2 at h
        omega
      · change CutGraphData.degree Q v = 1 at h
        omega
    obtain ⟨f⟩ := Fintype.card_pos_iff.mp hh
    exact hν ▸ Nat.zero_lt_of_lt f.val.1.isLt
  have hSum := (actual_refined_edge_count_and_length_sum U.gluing U.vertex U.new_incidence
    (fun e => H.length (τ e))).2.trans_le hLength
  refine ⟨hn,o,leaf,m,q,ι,τ,hτ,ho,U,hPos,hRead,?_⟩
  exact ⟨γ,hInj,hPhys,hDis,hPieces,hν,hSum,hRoot,a,hIso,hMarker,hIntegrand⟩

end WP.V5.Stage1.LiteralCutTransplant
