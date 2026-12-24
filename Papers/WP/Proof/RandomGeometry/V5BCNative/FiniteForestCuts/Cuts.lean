import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.HalfAngles
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestCuts.Half
import Papers.WP.Proof.RandomGeometry.V5BCNative.DecorationPath.PortPoint

/-! Full actual finite cut dictionary, including every black-port attachment.
The existing complete representation supplies its OWN e/r/positive gauge. -/
noncomputable section
namespace WP.V5.Brownian.BC.FiniteForestCuts
open Common VertexRoot FirstCut FiniteAnySidePriorProposal FiniteForestGeometry DecorationPath FiniteUniformRootMark
open WP.V5.Brownian.BC.Geometry CyclicReroot

def forestCut (d : FiniteForestSeed) (v : GraftVertex (finiteGraftedData d)) (j : Fin 3)
    (w : GraftVertex (finiteGraftedData d)) (k : Fin 3) : Prop :=
  forestPaired d v j w k ∧ forestHalf d v j ∧ forestHalf d w k

lemma diagram_cut (q : MarkedCode) (d : FiniteForestSeed)
    (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
    (r : Vertex (.inl (forgetMark q)) → Fin 3) (s : ℝ) (hs : 0<s)
    (hLeaf : ∀ v,IsLeaf (.inl (forgetMark q)) v ↔ forestLeaf d (e v))
    (hPair : ∀ v w j k,Paired (.inl (forgetMark q)) v j w k ↔
      forestPaired d (e v) (turnSide (r v) j) (e w) (turnSide (r w) k))
    (hL : ∀ v j,forestLambda d (e v) (turnSide (r v) j)=s*vertexLambdas (.inl (forgetMark q)) v j)
    (v w : Vertex (.inl (forgetMark q))) (j k : Fin 3) :
    CutPair (.inl (forgetMark q)) v j w k ↔
      forestCut d (e v) (turnSide (r v) j) (e w) (turnSide (r w) k) := by
  rw [CutPair,forestCut,hPair,diagram_half q d e r s hs hLeaf hL,
    diagram_half q d e r s hs hLeaf hL]

lemma strict_half_head_nonobtuse (t : FiniteTree)
    (ht : StrictAdmissible (Real.pi/2) t.1 t.2) :
    NonobtuseHalf (.inl t) (addressVertex (.inl t) [] (by trivial)) 0 := by
  rcases t with ⟨s,x⟩
  cases s with
  | nil => trivial
  | node a l r =>
    cases a
    apply (nonobtuse_incoming_iff _ _ (firstAngles l r x) rfl
      ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.2.1).mpr
    exact ht.2.2.2.2.1.le

lemma patch_boundary_cut (d : FiniteForestSeed) (hd : BlobPatchCell d.1 d.2.1.1)
    (p : BlackPort d.1) :
    CutPair (patchCode (finiteGraftedData d))
      (patchVertex (finiteGraftedData d) (portInterior d.1 hd.2.1 p)) (portSide d.1 p)
      (blackStub (finiteGraftedData d) p) 0 := by
  let i := portInterior d.1 hd.2.1 p
  have hI : IsInterior d.1 (interiorEmbedding d.1 i) := ⟨i,rfl⟩
  have hB : ¬IsInterior d.1 (vertexPartitionEquiv d.1.shape (Sum.inr p.val)) := by
    intro h
    exact p.property ((CyclicReroot.isInterior_leaf_iff d.1 p.val).mp h)
  exact (hd.2.2 (interiorEmbedding d.1 i) (vertexPartitionEquiv d.1.shape (Sum.inr p.val))
    (portSide d.1 p) 0 (portInterior_paired (finiteGraftedData d) hd.2.1 p)).2.1 ⟨hI,hB⟩

lemma actual_forest_boundary_cut (d : FiniteForestSeed) (hd : BlobPatchCell d.1 d.2.1.1)
    (hc : ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2)
    (p : BlackPort d.1) :
    forestCut d (Sum.inl (portInterior d.1 hd.2.1 p)) (portSide d.1 p)
      (Sum.inr ⟨p,firstChildVertex (finiteGraftedData d) p⟩) 0 := by
  have hp := patch_boundary_cut d hd p
  refine ⟨Or.inr (Or.inr (Or.inl ⟨p,portInterior d.1 hd.2.1 p,rfl,rfl,rfl,hp.1⟩)),?_,?_⟩
  · exact (root_half d _ _).mpr hp.2.1
  · exact (child_half d p _ 0).mpr (strict_half_head_nonobtuse (d.2.2 p) (hc p))

/-- Same actual complete representation, ALL original cut edges/half angles
and true selected black-port cuts, with no extra compatibility hypothesis. -/
theorem actual_finite_representation_cuts (q : MarkedCode) (d : FiniteForestSeed)
    (hrep : FiniteMarkedForestRepresents q d)
    (hc : ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2) :
    ∃ (e : Vertex (.inl (forgetMark q)) ≃ GraftVertex (finiteGraftedData d))
      (r : Vertex (.inl (forgetMark q)) → Fin 3),
      (∀ v w j k,CutPair (.inl (forgetMark q)) v j w k ↔
        forestCut d (e v) (turnSide (r v) j) (e w) (turnSide (r w) k)) ∧
      ∀ p : BlackPort d.1,forestCut d
        (Sum.inl (portInterior d.1 hrep.1.2.1 p)) (portSide d.1 p)
        (Sum.inr ⟨p,firstChildVertex (finiteGraftedData d) p⟩) 0 := by
  obtain ⟨hd,hn,e,r,s,hs,hLeaf,hPair,hL,hV,hPort,hPoint⟩ := hrep
  exact ⟨e,r,diagram_cut q d e r s hs hLeaf hPair hL,actual_forest_boundary_cut d hd hc⟩

end WP.V5.Brownian.BC.FiniteForestCuts
