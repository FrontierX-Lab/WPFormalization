import Papers.WP.Proof.RandomGeometry.V5BCNative.CompletionOriginBarrier.Barrier

/-! The actual child label, with its original patch-boundary offset cancelled,
now gives the whole-source metric barrier used in the paper. ALL ports and
all real finite/infinite descendants are retained. -/
noncomputable section
namespace WP.V5.Brownian.BC.CompletionOriginBarrier
open Common VertexRoot P0RootProposal RootForestAddresses RootForestEdges RootForestLocalData RootForestGeometry
open RootCutGeometry FiniteChainCompletion DecorationPath
open WP.V5.Brownian.BC.Geometry

lemma actual_source_child_label_gap (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m))
    (hAddr : ∀ z : RootAddressCarrier d,
      (e.symm (rootGraftCarrierEquiv d m z)).val=rootSourceAddress d z)
    (j : BlackPort d.1) (v : RealChildVertex (rootChildrenCode d j)) :
    incomingLabel (.inr w) (e.symm (Sum.inr ⟨j,v⟩))-
      incomingLabel (.inr w) (sourcePortVertex w d hd j)=incomingLabel (rootChildrenCode d j) v.val := by
  let p := v.val.val.getD []
  have hv : v.val.val=some p := real_child_address _ v
  have hp : ValidAddress (rootChildrenCode d j) p := by
    have h := v.val.property
    simpa only [hv] using h
  have hpv : addressVertex (rootChildrenCode d j) p hp=v.val := Subtype.ext hv.symm
  have hu := actual_source_child_address w d m e hAddr j v
  have hh := (actual_child_data w d hd j ⟨p,hp⟩ (e.symm (Sum.inr ⟨j,v⟩)) hu).2.1
  rw [hpv] at hh
  have hb : incomingLabel (.inr w) (sourcePortVertex w d hd j)=
      incomingLabel (P0RootProposal.patchCode d) (patchStub d j) :=
    (Classical.choose_spec (hd.2.2.2.2.1 j)).2.1
  rw [hh,hb]
  ring

theorem actual_original_child_barrier_at_route_length (F : ClassicalFiniteGeometrySource)
    (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m))
    (hAddr : ∀ z : RootAddressCarrier d,
      (e.symm (rootGraftCarrierEquiv d m z)).val=rootSourceAddress d z)
    (j : BlackPort d.1) (v : RealChildVertex (rootChildrenCode d j))
    (u : Vertex (.inr w)) (z : Triangle)
    (hin : ∃ p : List Bool,u.val=some p ∧ (rootPortPath d j++v.val.val.getD []).IsPrefix p)
    (R : ChainMetricRegularity (.inr w)) :
    max 0 (-decorationRouteLength ⟨d.1,(d.2.1,m,j)⟩-incomingLabel (rootChildrenCode d j) v.val/2)≤
      dist (sourceRecordedPoint w d hd m R) (pieceMap (.inr w) R u z) := by
  let a := rootPortPath d j++v.val.val.getD []
  have hv : (e.symm (Sum.inr ⟨j,v⟩)).val=some a := actual_source_child_address w d m e hAddr j v
  have hout : ¬∃ p : List Bool,(sourcePatchVertex w d hd m.1).val=some p ∧ a.IsPrefix p := by
    rintro ⟨p,hp,q,hq⟩
    have he : (patchInterior d m.1).val=some (rootPortPath d j++(v.val.val.getD []++q)) := by
      rw [←sourcePatchVertex_address w d hd m.1,hp,←hq]
      simp only [a,List.append_assoc]
    exact actual_patch_not_below_port d hd.1 m.1 j _ he
  have hh := actual_original_infinite_barrier_at_route_length F w d hd m j (e.symm (Sum.inr ⟨j,v⟩)) u a hv hout hin z R
  rw [actual_source_child_label_gap w d hd m e hAddr j v] at hh
  exact hh

theorem actual_original_child_barrier (F : ClassicalFiniteGeometrySource)
    (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m))
    (hAddr : ∀ z : RootAddressCarrier d,
      (e.symm (rootGraftCarrierEquiv d m z)).val=rootSourceAddress d z)
    (j : BlackPort d.1) (v : RealChildVertex (rootChildrenCode d j))
    (u : Vertex (.inr w)) (z : Triangle)
    (hin : ∃ p : List Bool,u.val=some p ∧ (rootPortPath d j++v.val.val.getD []).IsPrefix p)
    (R : ChainMetricRegularity (.inr w)) :
    max 0 (-cutLength ⟨d.1,(d.2.1,m,j)⟩-incomingLabel (rootChildrenCode d j) v.val/2)≤
      dist (sourceRecordedPoint w d hd m R) (pieceMap (.inr w) R u z) := by
  have hL := (actual_decorationRouteLength_bounds d.1 d.2.1 m hd.2.1.2.2 j).2
  exact (max_le_max le_rfl (by linarith only [hL])).trans
    (actual_original_child_barrier_at_route_length F w d hd m e hAddr j v u z hin R)

/-- The exact paper threshold excludes EVERY point beyond the actual edge
from the original closed 3r-ball; no infinite cactus axiom is supplied. -/
theorem actual_original_child_exclusion (F : ClassicalFiniteGeometrySource)
    (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m))
    (hAddr : ∀ z : RootAddressCarrier d,
      (e.symm (rootGraftCarrierEquiv d m z)).val=rootSourceAddress d z)
    (j : BlackPort d.1) (v : RealChildVertex (rootChildrenCode d j))
    (u : Vertex (.inr w)) (z : Triangle)
    (hin : ∃ p : List Bool,u.val=some p ∧ (rootPortPath d j++v.val.val.getD []).IsPrefix p)
    (R : ChainMetricRegularity (.inr w)) (r : ℝ)
    (hLabel : incomingLabel (rootChildrenCode d j) v.val < -6*r-2*cutLength ⟨d.1,(d.2.1,m,j)⟩) :
    3*r<dist (sourceRecordedPoint w d hd m R) (pieceMap (.inr w) R u z) := by
  have hb := actual_original_child_barrier F w d hd m e hAddr j v u z hin R
  have hh : 3*r< -cutLength ⟨d.1,(d.2.1,m,j)⟩-incomingLabel (rootChildrenCode d j) v.val/2 := by linarith
  exact hh.trans_le ((le_max_right 0 _).trans hb)

/-- The original negative-edge threshold with the actual Borel length of
the selected shared route. The original cut-source compatibility is
derived from `RootRepresents`. -/
theorem actual_original_child_exclusion_at_route_length (F : ClassicalFiniteGeometrySource)
    (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (j : BlackPort d.1) (v : RealChildVertex (rootChildrenCode d j))
    (u : Vertex (.inr w)) (z : Triangle)
    (hin : ∃ p : List Bool, u.val = some p ∧ (rootPortPath d j++v.val.val.getD []).IsPrefix p)
    (R : ChainMetricRegularity (.inr w)) (r : ℝ)
    (hLabel : incomingLabel (rootChildrenCode d j) v.val <
      -6*r-2*decorationRouteLength ⟨d.1,(d.2.1,m,j)⟩) :
    3*r < dist (sourceRecordedPoint w d hd m R) (pieceMap (.inr w) R u z) := by
  obtain ⟨e,hAddr,_,_,_,_⟩ := actual_complete_root_diagram w d hd m
  have hb := actual_original_child_barrier_at_route_length F w d hd m e hAddr j v u z hin R
  have hh : 3*r < -decorationRouteLength ⟨d.1,(d.2.1,m,j)⟩-
      incomingLabel (rootChildrenCode d j) v.val/2 := by linarith only [hLabel]
  exact hh.trans_le ((le_max_right 0 _).trans hb)

/-- No coordinate-compatibility premise: the SAME actual E and all black
child barriers are obtained from the old complete RootRepresents itself. -/
theorem actual_root_all_child_barriers (F : ClassicalFiniteGeometrySource)
    (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (R : ChainMetricRegularity (.inr w)) :
    ∃ e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m),
      (∀ s : RootAddressCarrier d,
        (e.symm (rootGraftCarrierEquiv d m s)).val=rootSourceAddress d s) ∧
      ∀ (j : BlackPort d.1) (v : RealChildVertex (rootChildrenCode d j))
        (u : Vertex (.inr w)) (z : Triangle),
        (∃ p : List Bool,u.val=some p ∧ (rootPortPath d j++v.val.val.getD []).IsPrefix p) →
        max 0 (-cutLength ⟨d.1,(d.2.1,m,j)⟩-incomingLabel (rootChildrenCode d j) v.val/2)≤
          dist (sourceRecordedPoint w d hd m R) (pieceMap (.inr w) R u z) := by
  obtain ⟨e,hAddr,_,_,_,_⟩ := actual_complete_root_diagram w d hd m
  exact ⟨e,hAddr,fun j v u z hin => actual_original_child_barrier F w d hd m e hAddr j v u z hin R⟩

end WP.V5.Brownian.BC.CompletionOriginBarrier
