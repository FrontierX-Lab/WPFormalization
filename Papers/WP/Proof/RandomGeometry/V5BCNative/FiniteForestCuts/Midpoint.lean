import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestCuts.Cuts
import Papers.WP.Proof.RandomGeometry.V5BCNative.ReviewedGeometry.ChildLevels
import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.CutLength

/-! The actual finite root recipe supplies the selected cut. Physical entry
height is NOT zero: only genuine level differences cancel its common gauge. -/
noncomputable section
namespace WP.V5.Brownian.BC.FiniteForestCuts
open Common VertexRoot FiniteAnySidePriorProposal FiniteUniformRootMark
open FiniteForestGeometry FiniteForestOriginLevels CutMidpointProposal OriginCactusProposal DecorationPath
open WP.V5.Brownian.BC.Geometry CyclicReroot

section Diagram
variable (q : MarkedCode) (d : FiniteForestSeed)
  (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
  (r : Vertex (.inl (forgetMark q)) → Fin 3) (s : ℝ) (hs : 0<s)
  (hLeaf : ∀ v,IsLeaf (.inl (forgetMark q)) v ↔ forestLeaf d (e v))
  (hPair : ∀ v w j k,Paired (.inl (forgetMark q)) v j w k ↔
    forestPaired d (e v) (turnSide (r v) j) (e w) (turnSide (r w) k))
  (hL : ∀ v j,forestLambda d (e v) (turnSide (r v) j)=s*vertexLambdas (.inl (forgetMark q)) v j)

include s hs hLeaf hPair hL
lemma actual_original_child_entry_cut (hd : BlobPatchCell d.1 d.2.1.1)
    (hc : ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2)
    (p : BlackPort d.1) :
    ∃ (b : Vertex (.inl (forgetMark q))) (k : Fin 3),
      CutPair (.inl (forgetMark q))
        (originalChildVertex q d e p (firstChildVertex (finiteGraftedData d) p))
        (originalChildSide q d e r p (firstChildVertex (finiteGraftedData d) p)) b k := by
  let i := portInterior d.1 hd.2.1 p
  let b := e.symm (Sum.inl i)
  let k := (portRotation (r b)).symm (portSide d.1 p)
  have hb : e b=Sum.inl i := e.apply_symm_apply _
  have hk : turnSide (r b) k=portSide d.1 p := by
    rw [←portRotation_apply]
    exact (portRotation (r b)).apply_symm_apply _
  have hE : e (originalChildVertex q d e p (firstChildVertex (finiteGraftedData d) p))=
      Sum.inr ⟨p,firstChildVertex (finiteGraftedData d) p⟩ := e.apply_symm_apply _
  have hcut := (diagram_cut q d e r s hs hLeaf hPair hL b
    (originalChildVertex q d e p (firstChildVertex (finiteGraftedData d) p)) k
    (originalChildSide q d e r p (firstChildVertex (finiteGraftedData d) p))).mpr
      (by erw [hb,hk,hE,actual_child_side_rotation];exact actual_forest_boundary_cut d hd hc p)
  exact ⟨b,k,hcut.1.symm,hcut.2.2,hcut.2.1⟩

end Diagram

/-- Actual complete finite recipe, epsilon0 OR1, ALL ports. The selected
midpoint premise of the earlier physical-level lemma is now PROVED from the
same full original/forest representation and true strict pi/2 children. -/
theorem actual_finite_child_levels_from_representation (q : MarkedCode) (d : FiniteForestSeed)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hrep : FiniteMarkedForestRepresents q d)
    (hc : ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2)
    (R : FiniteRealization (forgetMark q)) :
    ∃ (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
      (r : Vertex (.inl (forgetMark q)) → Fin 3),
      ∀ (p : BlackPort d.1) (v : RealChildVertex (.inl (d.2.2 p))),
        physicalSideLevel (forgetMark q) R (originalChildVertex q d e p v)
          (originalChildSide q d e r p v)-
        finiteSignedOriginDistance (forgetMark q) R
          (pieceMap (.inl (forgetMark q)) R.geometry.regular.metric
            (originalChildVertex q d e p (firstChildVertex (finiteGraftedData d) p))
            (triangleSide (originalChildSide q d e r p (firstChildVertex (finiteGraftedData d) p))
              (vertexCentre (.inl (forgetMark q))
                (originalChildVertex q d e p (firstChildVertex (finiteGraftedData d) p))
                (originalChildSide q d e r p (firstChildVertex (finiteGraftedData d) p)))))=
          incomingLabel (.inl (d.2.2 p)) v.val/2 := by
  obtain ⟨hd,hn,e,r,s,hs,hLeaf,hPair,hL,hV,hPort,hPoint⟩ := hrep
  refine ⟨e,r,?_⟩
  intro p v
  obtain ⟨b,k,hcut⟩ := actual_original_child_entry_cut q d e r s hs hLeaf hPair hL hd hc p
  exact ReviewedGeometry.actual_child_levels_relative_to_cut q d e r s hs hq hL R p b k hcut v

end WP.V5.Brownian.BC.FiniteForestCuts
