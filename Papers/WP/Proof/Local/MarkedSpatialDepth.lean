import Papers.WP.Proof.Local.MarkedSpatialAverage
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinarySpatialPhysicalLabels

/-! Depth and label are read at the same index. We follow the actual
ordered-child decomposition of OrdinarySpatialCylinder.labels_eq_rankPaths. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

private def depthChild (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) : OrdinaryExplorationTree :=
  let r := ordinaryRootReadout t.val.val
  let h := ordinaryRootReadout_child_strict_and_size t j
  ⟨⟨r.2.2 j,h.1⟩,h.2.1⟩

theorem depths_eq_rankPaths (φ : OrdinarySpatialCylinder) (t : OrdinaryExplorationTree)
    (hWord : ordinaryDegreeWordReadout t.val.val = φ.word) (d : ℕ) (L : ℝ) :
    (ordinarySpatialPreorder t d L).map OrdinarySpatialVisit.depth =
      φ.rankPaths.map (fun p => d + p.length) := by
  induction φ generalizing t d L with
  | @node k f hf children ih =>
    let r := ordinaryRootReadout t.val.val
    let slots := ordinaryRootBlackOrder r.1
    let Δ (j : OrdinaryRootBlackSlot r.1.1 r.1.2) :=
      actualBlackMutantPhysicalLabelIncrement (actualOrdinaryMarkedPhysicalChild r j)
    obtain ⟨hk,hWords⟩ := (actualOrdinaryDegreeWord_childShape t k
      (fun i => (children i).word) (fun i => (children i).word_reads)).mp hWord
    have hK : slots.length = k := hk
    let e (i : Fin k) := ordinaryRootBlackOrderEquiv r.1 (Fin.cast hK.symm i)
    have hSlots : List.ofFn e = slots := by
      have hGet : (fun i : Fin k => slots[(Fin.cast hK.symm i).val]) = e := by
        funext i
        exact (ordinaryRootBlackOrderEquiv_apply r.1 _).symm
      rw [← hGet]
      apply List.ext_getElem
      · simp only [List.length_ofFn,hK]
      · intro n hn hns
        simp only [List.getElem_ofFn,Fin.val_cast]
    have hW : ordinarySpatialPreorder t d L = ⟨slots.length,d,L⟩ ::
        slots.flatMap (fun j => ordinarySpatialPreorder (depthChild t j) (d+1)
          (L + Δ j)) := by
      rw [ordinarySpatialPreorder]
      rfl
    have hChild (i : Fin k) :
        ordinaryDegreeWordReadout (depthChild t (e i)).val.val = (children i).word := by
      have hEq : ordinaryOrderedFiniteChildren k r i = (depthChild t (e i)).val.val := by
        unfold ordinaryOrderedFiniteChildren
        exact dite_eq_left hK
      rw [← hEq]
      exact hWords i
    rw [hW,rankPaths]
    simp only [List.map_cons,List.length_nil,add_zero,List.map_flatMap]
    congr 1
    rw [← hSlots,List.flatMap_def,List.map_ofFn,List.map_flatten]
    apply congrArg List.flatten
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    change (ordinarySpatialPreorder (depthChild t (e i)) (d+1) (L+Δ (e i))).map
      OrdinarySpatialVisit.depth =
      ((children i).rankPaths.map (List.cons i.val)).map (fun p =>
        d + p.length)
    rw [ih i _ (hChild i) (d+1) (L+Δ (e i)),List.map_map]
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply,List.length_cons]
    omega

theorem actual_rank_depths (s : MarkedSpatialShape) (t : OrdinaryExplorationTree)
    (h : ordinaryMarkedWordReadout t.val.val = s.code) :
    s.cylinder.rankPaths.map List.length = actualOrdinaryPreorderDepthWord t := by
  have hw : ordinaryDegreeWordReadout t.val.val = s.cylinder.word := by
    rw [cylinder_word,← h,ordinaryMarkedWordReadout_map_fst]
  have hh := depths_eq_rankPaths s.cylinder t hw 0 0
  rw [(ordinarySpatialPreorder_projections t 0 0).2] at hh
  simpa using hh.symm

theorem actual_rank_label (s : MarkedSpatialShape) (t : OrdinaryExplorationTree)
    (h : ordinaryMarkedWordReadout t.val.val = s.code) (i : ℕ) :
    (ordinarySpatialCoordinates t.val.val).2.2 i =
      ordinarySpatialRankLabel ((s.cylinder.rankPaths[i]?).getD []) t.val.val := by
  apply coordinate_label_eq_rankPath
  rw [cylinder_word,← h,ordinaryMarkedWordReadout_map_fst]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
