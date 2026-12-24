import Papers.WP.Proof.RandomGeometry.V5BCNative.CompletionOriginBarrier.ChainBounds

/-! One explicit finite depth includes every actual patch triangle and every
actual boundary first child. Its finite completion keeps all local data. -/
noncomputable section
namespace WP.V5.Brownian.BC.CompletionOriginBarrier
open Common VertexRoot P0RootProposal RootForestAddresses RootForestEdges RootForestLocalData RootForestGeometry
open RootCutGeometry FiniteChainCompletion
open WP.V5.Brownian.BC.Geometry

def addressDepth (c : Code) (v : Vertex c) : ℕ := (v.val.map List.length).getD 0

def observationDepth (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d) : ℕ :=
  Finset.univ.sup (fun i : InteriorIndex d.1 => addressDepth (.inr w) (sourcePatchVertex w d hd i))+
    Finset.univ.sup (fun j : BlackPort d.1 => addressDepth (.inr w) (sourcePortVertex w d hd j))+1

def patchBounded (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (h : ℕ) (hH : observationDepth w d hd≤h) (i : InteriorIndex d.1) : BoundedVertex (.inr w) h :=
  ⟨sourcePatchVertex w d hd i,by
    intro p hp
    have hh : addressDepth (.inr w) (sourcePatchVertex w d hd i)≤
        Finset.univ.sup (fun i : InteriorIndex d.1 => addressDepth (.inr w) (sourcePatchVertex w d hd i)) :=
      Finset.le_sup (f := fun i : InteriorIndex d.1 => addressDepth (.inr w) (sourcePatchVertex w d hd i)) (Finset.mem_univ i)
    have he : addressDepth (.inr w) (sourcePatchVertex w d hd i)=p.length := by
      simp only [addressDepth,hp,Option.map_some,Option.getD_some]
    rw [he] at hh
    unfold observationDepth at hH
    omega⟩

def portBounded (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (h : ℕ) (hH : observationDepth w d hd≤h) (j : BlackPort d.1) : BoundedVertex (.inr w) h :=
  ⟨sourcePortVertex w d hd j,by
    intro p hp
    have hh : addressDepth (.inr w) (sourcePortVertex w d hd j)≤
        Finset.univ.sup (fun j : BlackPort d.1 => addressDepth (.inr w) (sourcePortVertex w d hd j)) :=
      Finset.le_sup (f := fun j : BlackPort d.1 => addressDepth (.inr w) (sourcePortVertex w d hd j)) (Finset.mem_univ j)
    have he : addressDepth (.inr w) (sourcePortVertex w d hd j)=p.length := by
      simp only [addressDepth,hp,Option.map_some,Option.getD_some]
    rw [he] at hh
    unfold observationDepth at hH
    omega⟩

def finitePatchVertex (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (h : ℕ) (hH : observationDepth w d hd≤h) (i : InteriorIndex d.1) : Vertex (.inl (completion w h)) :=
  intoFinite w h (patchBounded w d hd h hH i)

def finitePortVertex (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (h : ℕ) (hH : observationDepth w d hd≤h) (j : BlackPort d.1) : Vertex (.inl (completion w h)) :=
  intoFinite w h (portBounded w d hd h hH j)

lemma finitePatchVertex_address (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (h : ℕ) (hH : observationDepth w d hd≤h) (i : InteriorIndex d.1) :
    (finitePatchVertex w d hd h hH i).val=(patchInterior d i).val := sourcePatchVertex_address w d hd i

lemma finitePortVertex_address (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (h : ℕ) (hH : observationDepth w d hd≤h) (j : BlackPort d.1) :
    (finitePortVertex w d hd h hH j).val=(patchStub d j).val := sourcePortVertex_address w d hd j

lemma finitePatchVertex_data (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (h : ℕ) (hH : observationDepth w d hd≤h) (i : InteriorIndex d.1) :
    vertexAngles (.inl (completion w h)) (finitePatchVertex w d hd h hH i)=
      vertexAngles (P0RootProposal.patchCode d) (patchInterior d i) ∧
    (∀ j : Fin 3,vertexLambdas (.inl (completion w h)) (finitePatchVertex w d hd h hH i) j=
      vertexLambdas (P0RootProposal.patchCode d) (patchInterior d i) j) ∧
    ∀ j : Fin 3,vertexCentre (.inl (completion w h)) (finitePatchVertex w d hd h hH i) j=
      vertexCentre (P0RootProposal.patchCode d) (patchInterior d i) j := by
  have hs := actual_patch_data w d hd i (sourcePatchVertex w d hd i) (sourcePatchVertex_address w d hd i)
  have ht := actual_intoFinite_data w h (patchBounded w d hd h hH i)
  refine ⟨ht.1.trans hs.1,?_,?_⟩
  · intro j
    exact (actual_intoFinite_lambdas w h (patchBounded w d hd h hH i) j).trans (hs.2.2.1 j)
  · intro j
    exact (actual_intoFinite_centres w h (patchBounded w d hd h hH i) j).trans (hs.2.2.2 j)

lemma finitePatchVertex_paired (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (h : ℕ) (hH : observationDepth w d hd≤h) (i l : InteriorIndex d.1) (j k : Fin 3) :
    Paired (.inl (completion w h)) (finitePatchVertex w d hd h hH i) j (finitePatchVertex w d hd h hH l) k ↔
      Paired (P0RootProposal.patchCode d) (patchInterior d i) j (patchInterior d l) k :=
  paired_address_congr _ _ _ _ _ _ (finitePatchVertex_address w d hd h hH i)
    (finitePatchVertex_address w d hd h hH l) j k

lemma actual_intoFinite_cut (w : Spine 0) (h : ℕ) (v u : BoundedVertex (.inr w) h) (j k : Fin 3) :
    CutPair (.inl (completion w h)) (intoFinite w h v) j (intoFinite w h u) k ↔
      CutPair (.inr w) v.val j u.val k := by
  have hPair := paired_address_congr (.inl (completion w h)) (.inr w)
    (intoFinite w h v) (intoFinite w h u) v.val u.val rfl rfl j k
  have hV := (actual_intoFinite_data w h v).1
  have hU := (actual_intoFinite_data w h u).1
  have hLV : vertexLambdas (.inl (completion w h)) (intoFinite w h v)=vertexLambdas (.inr w) v.val :=
    funext (actual_intoFinite_lambdas w h v)
  have hLU : vertexLambdas (.inl (completion w h)) (intoFinite w h u)=vertexLambdas (.inr w) u.val :=
    funext (actual_intoFinite_lambdas w h u)
  simp only [CutPair,hPair,NonobtuseHalf,hV,hU,hLV,hLU]

lemma finitePortVertex_cut (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (h : ℕ) (hH : observationDepth w d hd≤h) (j : BlackPort d.1) :
    CutPair (.inl (completion w h))
      (finitePatchVertex w d hd h hH (DecorationPath.portInterior d.1 (DecorationPath.mark_associatedCount_pos d.1 m) j))
      (DecorationPath.portSide d.1 j) (finitePortVertex w d hd h hH j) 0 := by
  let hp := DecorationPath.mark_associatedCount_pos d.1 m
  let i := DecorationPath.portInterior d.1 hp j
  obtain ⟨b,hb,_,hCut⟩ := hd.2.2.2.2.1 j
  have hpair := DecorationPath.portInterior_paired (rootGraftedData d m) hp j
  obtain ⟨a,ha,hcut⟩ := hCut i (DecorationPath.portSide d.1 j) 0 hpair
  have hae : a=sourcePatchVertex w d hd i := Subtype.ext (ha.trans (sourcePatchVertex_address w d hd i).symm)
  have hbe : b=sourcePortVertex w d hd j := Subtype.ext (hb.trans (sourcePortVertex_address w d hd j).symm)
  rw [hae,hbe] at hcut
  exact (actual_intoFinite_cut w h (patchBounded w d hd h hH i)
    (portBounded w d hd h hH j) (DecorationPath.portSide d.1 j) 0).mpr hcut

end WP.V5.Brownian.BC.CompletionOriginBarrier
